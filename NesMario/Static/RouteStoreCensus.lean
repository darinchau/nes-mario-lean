import NesMario.Static.Cfg

/-!
# Static census of route-reaching stores and read-modify-writes

Every memory-writing instruction (`STA STX STY SAX SHA SHX SHY TAS` and the memory forms
`ASL LSR ROL ROR INC DEC SLO RLA SRE RRA DCP ISC`) at a node of the dispatch-closed CFG
(`cfgNodes`, 10,708 nodes) whose effective address *can* be one of

* `$075C` LevelNumber, `$075F` WorldNumber, `$0760` AreaNumber (the route key), or
* `$077A` NumberOfPlayers,

including their `$0800-$1FFF` mirrors, is one of 61 listed sites
(`route_store_census`, `native_decide` over the ROM bytes):

* `routeDirectSites` (11): absolute operand is a watched byte - the ten route-writer
  instructions of `Bounds.RouteOnePlayer` plus `$8293: sta NumberOfPlayers`;
* `routeIndexedSites` (40): `abs,X` / `abs,Y` whose 256-byte window contains a watched byte;
* `routeIndirectSites` (10): `(zp),Y` stores, whose address is a RAM pointer.

Every other memory write at a node misses all four bytes for *every* register and RAM
value. So the corrected (block-relativized) `hstore`/`hrmw` obligations reduce to
run-time index / pointer bounds at the 50 indexed and indirect sites (plus the
`InitializeMemory` reset clear at `$90DC`).
`tools/route/store_census.py` generates the lists.
-/

set_option maxRecDepth 1000000

namespace NesMario.Static

open NesMario

/-- RAM index of a watched byte: the route key or NumberOfPlayers (with mirrors). -/
def watchedAddr (a : UInt16) : Bool :=
  a < 0x2000 && ((a &&& 0x7FF) == 0x75C || (a &&& 0x7FF) == 0x75F ||
    (a &&& 0x7FF) == 0x760 || (a &&& 0x7FF) == 0x77A)

/-- Every opcode family that writes its effective address. -/
def writesMemMn : Mn → Bool
  | .STA | .STX | .STY | .SAX | .SHA | .SHX | .SHY | .TAS
  | .ASL | .LSR | .ROL | .ROR | .INC | .DEC
  | .SLO | .RLA | .SRE | .RRA | .DCP | .ISC => true
  | _ => false

/-- Whether some register/RAM valuation makes the effective address a watched byte. -/
def mayHitWatched (pc : UInt16) : Bool :=
  match staticMode pc with
  | .abr | .abw => watchedAddr (romWordAt (pc + 1))
  | .axm | .axr | .axw | .aym | .ayr | .ayw =>
      (List.range 256).any fun i => watchedAddr (romWordAt (pc + 1) + i.toUInt16)
  | .ixr | .ixw | .iym | .iyr | .iyw => true
  | _ => false

def routeDirectSites : List UInt16 :=
  [0x8293, 0x830E, 0x8316, 0x846F, 0x8472, 0x8478, 0xB2FD, 0xB315, 0xDF26, 0xDF3B, 0xDF3E]

def routeIndexedSites : List UInt16 :=
  [0x81E2, 0x81FC, 0x8202, 0x8208, 0x8E7B, 0x8E89, 0x8E8E, 0x90AE, 0x929E, 0x92A2,
   0x9408, 0x9448, 0x9464, 0x94B3, 0x9578, 0x9659, 0x9757, 0x976B, 0x9783, 0x979B,
   0x97A5, 0x981E, 0x9879, 0x987E, 0x9892, 0x98D3, 0x98D9, 0x992C, 0x9975, 0x9989,
   0x9A70, 0x9A79, 0x9AF8, 0x9AFD, 0x9B9D, 0x9BB6, 0xBAB0, 0xD7E6, 0xD7FC, 0xFFF7]

def routeIndirectSites : List UInt16 :=
  [0x871C, 0x90DC, 0x94F7, 0xB9B5, 0xBD4B, 0xBE35, 0xBEF4, 0xDE20, 0xE007, 0xF3BD]

def routeStoreSites : List UInt16 := routeDirectSites ++ routeIndexedSites ++ routeIndirectSites

/-- Completeness: no other memory write in the CFG can reach a watched byte. -/
theorem route_store_census : ∀ pc ∈ cfgNodes.toList,
    writesMemMn (staticMn pc) = true → mayHitWatched pc = true →
      pc ∈ routeStoreSites := by
  native_decide

/-- Exactness: every listed site is a CFG node, writes memory, and can reach a watched byte. -/
theorem route_store_sites_exact : ∀ pc ∈ routeStoreSites,
    pc ∈ cfgNodes.toList ∧ writesMemMn (staticMn pc) = true ∧ mayHitWatched pc = true := by
  native_decide

/-- The direct sites are exactly the absolute-mode writes to a watched byte. -/
theorem route_direct_sites_abs : ∀ pc ∈ routeDirectSites,
    (staticMode pc == .abr || staticMode pc == .abw) = true ∧
      watchedAddr (romWordAt (pc + 1)) = true := by
  native_decide

theorem routeStoreSites_length : routeStoreSites.length = 61 := by decide

end NesMario.Static

#print axioms NesMario.Static.route_store_census
#print axioms NesMario.Static.route_store_sites_exact
