# 114 — Route entry domain: genuine boundary, with correction

Status: historical boundary note.  The user selected option (a), post-boot reachability
(m01924); the explicit domain and conditional validity induction are now implemented in
`notes/115-post-boot-route-domain.md` and `NesMario/Bounds/RouteDomain.lean`.  The actual
SMB step law remains open.

## Correct finding

`MachineRouteValid entry` currently quantifies over every raw frame key of an arbitrary
`Nes` entry state.  `NesMario/Bounds/RouteGraph.lean` now proves:

```lean
machineRouteValid_not_of_world (entry : Nes)
  (hworld : 8 ≤ Smb.worldNumber entry.ram) : ¬ MachineRouteValid entry
```

A concrete scratch counterexample uses a valid `Nes` record with zero-filled RAM except
`RAM[0x075f] = 8`, empty PRG/CHR, and default other fields.  Its initial machine key is
`⟨8, 0, 0⟩`; the scratch example discharges `8 ≤ worldNumber` by `decide` and applies the
theorem.  Therefore validity cannot be asserted for arbitrary machine states without a
reachable-state or well-formed-entry hypothesis.

This is not a claim that ordinary power-on or the reference replay is invalid.

## Withdrawn stale-interface experiment

An earlier uncommitted experiment claimed that `Nes.rom rom` had zero RAM and used `Nes.power`
as a structure projection.  Rebuilding the actual source rejected those declarations:
`NesMario.Nes.rom` and `NesMario.Nes.power` do not exist.  The scratch environment had stale
interfaces; both phantom declarations and the associated note claims were removed before this
checkpoint.  The actual `Nes.ofINes` implementation returns `ram := zeros 0x800`, so the initial
`Nes.ofINes` state has world/level/area `(0, 0, 0)` and is valid.  No power-on counterexample is
claimed here.

## Why this blocks the ordered plan

The requested item 1 was to prove valid RAM keys on reachable states.  The current generic
machine interface quantifies over arbitrary `entry : Nes`; the theorem above shows that this
unqualified proposition is false.  The exact target's reachability domain must therefore be
made explicit before a sound `MachineRouteValid` proof or a downstream `RouteStepLaw` proof can
be stated.

The needed choices are:

1. Prove and use an invariant that the concrete target entry is a reachable post-boot state and
   that all its successors satisfy valid indices.  This is the most faithful but largest task.
2. Add an explicit `RouteEntryOk`/`MachineRouteValid` hypothesis at the global theorem boundary,
   discharge it later for the concrete entry, and refine the step law for exceptional states.
3. Restrict the theorem to a smaller reachable segment after initialization, and handle
   initialization separately.

Do not replace this with a bare assertion that all RAM writes are valid: RAM is byte-writable,
and arbitrary CPU control can write malformed values.  Non-ACE, valid dispatch, and bounded
index properties remain separate obligations.

## Unchanged artifacts

The finite graph, valid-key closure, compression correctness, generic conditional step-law
bridge, and the conditional 13,322-frame arithmetic are unchanged.  No item-2 machine step law
or item-3 endpoint/loop/per-path bound has been claimed.
