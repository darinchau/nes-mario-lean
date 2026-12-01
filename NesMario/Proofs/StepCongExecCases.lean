import NesMario.Proofs.StepCongExec

namespace NesMario
open Flag

set_option maxHeartbeats 1000000 in
theorem exec_cong (mn : Mn) : CongM (exec mn) := by
  cases mn
  case AAL =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => accOp aslF)
    · intros; rfl
    · intro _; exact accOp_cong _
  case ADC =>
    simp [CongM, exec, adc, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case ALR =>
    simp [CongM, exec, setA, modP, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case ANC =>
    simp [CongM, exec, setA, modP, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case AND =>
    simp [CongM, exec, setA, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case ANE =>
    simp [CongM, exec, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case ARR =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun rm => do
      let a := (← get).a &&& rm
      let r := (if (← flag C) then (0x80 : UInt8) else 0) ||| (a >>> 1)
      let p := setNZ (setFlag (setFlag (← get).p C (r &&& 0x40 != 0)) V
        ((r &&& 0x40 != 0) != (r &&& 0x20 != 0))) r
      modify fun n => { n with a := r, p := p })
    · intros; rfl
    · intro rm
      apply CongM.getBindField (fun n => n.a) (fun a0 => do
        let a := a0 &&& rm
        let r := (if (← flag C) then (0x80 : UInt8) else 0) ||| (a >>> 1)
        let p := setNZ (setFlag (setFlag (← get).p C (r &&& 0x40 != 0)) V
          ((r &&& 0x40 != 0) != (r &&& 0x20 != 0))) r
        modify fun n => { n with a := r, p := p })
      · intros; rfl
      · intro a0
        dsimp only
        apply CongM.bind (flag_cong C)
        intro c
        apply CongM.getBindField (fun n => n.p) (fun p0 => do
          let r := (if c then (0x80 : UInt8) else 0) ||| ((a0 &&& rm) >>> 1)
          let p := setNZ (setFlag (setFlag p0 C (r &&& 0x40 != 0)) V
            ((r &&& 0x40 != 0) != (r &&& 0x20 != 0))) r
          modify fun n => { n with a := r, p := p })
        · intros; rfl
        · intro p0
          apply CongM.modify
          intro n
          rfl
  case ASL =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => rmw fun m c => let (r,c) := aslF m c; (r, some c))
    · intros; rfl
    · intro _; exact rmw_cong _
  case BCC =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => do branch !(← flag C))
    · intros; rfl
    · intro _
      apply CongM.bind (flag_cong C)
      intro c
      exact branch_cong (!c)
  case BCS =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => do branch (← flag C))
    · intros; rfl
    · intro _
      apply CongM.bind (flag_cong C)
      intro c
      exact branch_cong c
  case BEQ =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => do branch (← flag Z))
    · intros; rfl
    · intro _
      apply CongM.bind (flag_cong Z)
      intro c
      exact branch_cong c
  case BIT =>
    simp [CongM, exec, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case BMI =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => do branch (← flag N))
    · intros; rfl
    · intro _
      apply CongM.bind (flag_cong N)
      intro c
      exact branch_cong c
  case BNE =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => do branch !(← flag Z))
    · intros; rfl
    · intro _
      apply CongM.bind (flag_cong Z)
      intro c
      exact branch_cong (!c)
  case BPL =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => do branch !(← flag N))
    · intros; rfl
    · intro _
      apply CongM.bind (flag_cong N)
      intro c
      exact branch_cong (!c)
  case BVC =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => do branch !(← flag V))
    · intros; rfl
    · intro _
      apply CongM.bind (flag_cong V)
      intro c
      exact branch_cong (!c)
  case BVS =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => do branch (← flag V))
    · intros; rfl
    · intro _
      apply CongM.bind (flag_cong V)
      intro c
      exact branch_cong c
  case CLC =>
    simp [CongM, exec, modP, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case CLD =>
    simp [CongM, exec, modP, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case CLI =>
    simp [CongM, exec, modP, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case CLV =>
    simp [CongM, exec, modP, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case CMP =>
    simp [CongM, exec, cmp, modP, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case CPX =>
    simp [CongM, exec, cmp, modP, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case CPY =>
    simp [CongM, exec, cmp, modP, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case DEC =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => rmw fun m _ => (m - 1, none))
    · intros; rfl
    · intro _; exact rmw_cong _
  case DEX =>
    simp [CongM, exec, setX, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case DEY =>
    simp [CongM, exec, setY, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case EOR =>
    simp [CongM, exec, setA, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case INC =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => rmw fun m _ => (m + 1, none))
    · intros; rfl
    · intro _; exact rmw_cong _
  case INX =>
    simp [CongM, exec, setX, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case INY =>
    simp [CongM, exec, setY, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case JAM =>
    simp [CongM, exec, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case JMP =>
    simp [CongM, exec, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case LAR =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => accOp lsrF)
    · intros; rfl
    · intro _; exact accOp_cong _
  case LAS =>
    simp [CongM, exec, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case LAX =>
    simp [CongM, exec, setA, setX, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case LDA =>
    simp [CongM, exec, setA, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case LDX =>
    simp [CongM, exec, setX, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case LDY =>
    simp [CongM, exec, setY, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case LSR =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => rmw fun m c => let (r,c) := lsrF m c; (r, some c))
    · intros; rfl
    · intro _; exact rmw_cong _
  case LXA =>
    simp [CongM, exec, setA, setX, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case NOP =>
    simp [CongM, exec, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case ORA =>
    simp [CongM, exec, setA, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case RAL =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => accOp rolF)
    · intros; rfl
    · intro _; exact accOp_cong _
  case RAR =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => accOp rorF)
    · intros; rfl
    · intro _; exact accOp_cong _
  case ROL =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => rmw fun m c => let (r,c) := rolF m c; (r, some c))
    · intros; rfl
    · intro _; exact rmw_cong _
  case ROR =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => rmw fun m c => let (r,c) := rorF m c; (r, some c))
    · intros; rfl
    · intro _; exact rmw_cong _
  case SBC =>
    simp [CongM, exec, adc, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case SBX =>
    simp [CongM, exec, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case SEC =>
    simp [CongM, exec, modP, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case SED =>
    simp [CongM, exec, modP, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case SEI =>
    simp [CongM, exec, modP, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case STA =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => do
      let ta ← getTa
      let a ← getField (fun n => n.a)
      wr ta a)
    · intros; rfl
    · intro _
      apply CongM.bind getTa_cong
      intro ta
      apply CongM.bind getA_cong
      intro a
      exact wr_cong ta a
  case STX =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => do
      let ta ← getTa
      let x ← getField (fun n => n.x)
      wr ta x)
    · intros; rfl
    · intro _
      apply CongM.bind getTa_cong
      intro ta
      apply CongM.bind getX_cong
      intro x
      exact wr_cong ta x
  case STY =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => do
      let ta ← getTa
      let y ← getField (fun n => n.y)
      wr ta y)
    · intros; rfl
    · intro _
      apply CongM.bind getTa_cong
      intro ta
      apply CongM.bind getY_cong
      intro y
      exact wr_cong ta y
  case TAX =>
    simp [CongM, exec, setX, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case TAY =>
    simp [CongM, exec, setY, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case TSX =>
    simp [CongM, exec, setX, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case TXA =>
    simp [CongM, exec, setA, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case TXS =>
    simp [CongM, exec, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case TYA =>
    simp [CongM, exec, setA, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case USB =>
    simp [CongM, exec, adc, setNZ, setFlag, Nes.clean, pureId, bindId, mapId,
      StateT.run_get, StateT.run_modify]
  case BRK =>
    simp only [exec]
    refine CongM.getBindField (fun n => n.rm) (fun _ => _) (by intros; rfl) ?_
    intro _
    apply CongM.bind (by
      apply CongM.modify
      intro n
      rfl)
    intro _
    apply CongM.getBindField (fun n => n.pc) (fun pc => do
      push (pc >>> 8).toUInt8
      push pc.toUInt8
      let vec : UInt16 := if (← get).nmiShould then 0xFFFA else 0xFFFE
      modify fun n => { n with nmiShould := false }
      push ((← get).p ||| B ||| U)
      modP (· ||| I)
      let lo ← rd vec
      let hi ← rd (vec + 1)
      modify fun n => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8), nmiDelay := false })
    · intros; rfl
    · intro pc
      apply CongM.bind (push_cong _)
      intro _
      apply CongM.bind (push_cong _)
      intro _
      apply CongM.getBindField (fun n => n.nmiShould) (fun nmi => do
        let vec : UInt16 := if nmi then 0xFFFA else 0xFFFE
        modify fun n => { n with nmiShould := false }
        push ((← get).p ||| B ||| U)
        modP (· ||| I)
        let lo ← rd vec
        let hi ← rd (vec + 1)
        modify fun n => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8), nmiDelay := false })
      · intros; rfl
      · intro nmi
        dsimp only
        apply CongM.bind (by apply CongM.modify; intro n; rfl)
        intro _
        apply CongM.getBindField (fun n => n.p) (fun p => do
          push (p ||| B ||| U)
          modP (· ||| I)
          let lo ← rd (if nmi then (0xFFFA : UInt16) else 0xFFFE)
          let hi ← rd ((if nmi then (0xFFFA : UInt16) else 0xFFFE) + 1)
          modify fun n => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8), nmiDelay := false })
        · intros; rfl
        · intro p
          apply CongM.bind (push_cong _)
          intro _
          apply CongM.bind (modP_cong _)
          intro _
          apply CongM.bind (rd_cong _)
          intro lo
          apply CongM.bind (rd_cong _)
          intro hi
          apply CongM.modify
          intro n
          rfl
  case JSR =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => do
      let _ ← rd (← get).pc
      let pc := (← get).pc - 1
      push (pc >>> 8).toUInt8
      push pc.toUInt8
      modify fun n => { n with pc := n.ta })
    · intros; rfl
    · intro _
      apply CongM.getBindField (fun n => n.pc) (fun pc0 => do
        let _ ← rd pc0
        let pc := (← get).pc - 1
        push (pc >>> 8).toUInt8
        push pc.toUInt8
        modify fun n => { n with pc := n.ta })
      · intros; rfl
      · intro pc0
        apply CongM.bind (rd_cong _)
        intro _
        apply CongM.getBindField (fun n => n.pc) (fun pc => do
          push ((pc - 1) >>> 8).toUInt8
          push (pc - 1).toUInt8
          modify fun n => { n with pc := n.ta })
        · intros; rfl
        · intro pc
          apply CongM.bind (push_cong _)
          intro _
          apply CongM.bind (push_cong _)
          intro _
          apply CongM.modify
          intro n
          rfl
  case RTS =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => do
      let s ← pullS
      let _ ← rd (← get).pc
      let _ ← rd (← get).pc
      let lo ← rd s
      let s ← pullS
      let hi ← rd s
      modify fun n => { n with pc := (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + 1 })
    · intros; rfl
    · intro _
      apply CongM.bind pullS_cong
      intro s
      apply CongM.getBindField (fun n => n.pc) (fun pc => do
        let _ ← rd pc
        let _ ← rd (← get).pc
        let lo ← rd s
        let s ← pullS
        let hi ← rd s
        modify fun n => { n with pc := (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + 1 })
      · intros; rfl
      · intro pc
        apply CongM.bind (rd_cong _)
        intro _
        apply CongM.getBindField (fun n => n.pc) (fun pc => do
          let _ ← rd pc
          let lo ← rd s
          let s ← pullS
          let hi ← rd s
          modify fun n => { n with pc := (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + 1 })
        · intros; rfl
        · intro pc
          apply CongM.bind (rd_cong _)
          intro _
          apply CongM.bind (rd_cong _)
          intro lo
          apply CongM.bind pullS_cong
          intro s
          apply CongM.bind (rd_cong _)
          intro hi
          apply CongM.modify
          intro n
          rfl
  case RTI =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => do
      let s ← pullS
      let _ ← rd (← get).pc
      let p ← rd s
      modP fun _ => p &&& 0xCF
      let lo ← rd (← pullS)
      let hi ← rd (← pullS)
      modify fun n => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8) })
    · intros; rfl
    · intro _
      apply CongM.bind pullS_cong
      intro s
      apply CongM.getBindField (fun n => n.pc) (fun pc => do
        let _ ← rd pc
        let p ← rd s
        modP fun _ => p &&& 0xCF
        let lo ← rd (← pullS)
        let hi ← rd (← pullS)
        modify fun n => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8) })
      · intros; rfl
      · intro pc
        apply CongM.bind (rd_cong _)
        intro _
        apply CongM.bind (rd_cong _)
        intro p
        apply CongM.bind (modP_cong _)
        intro _
        apply CongM.bind pullS_cong
        intro slo
        apply CongM.bind (rd_cong _)
        intro lo
        apply CongM.bind pullS_cong
        intro shi
        apply CongM.bind (rd_cong _)
        intro hi
        apply CongM.modify
        intro n
        rfl
  case PHA =>
    simp only [exec]
    change CongM (getField (fun n : Nes => n.rm) >>= fun _ =>
      getField (fun n : Nes => n.a) >>= fun a => push a)
    exact CongM.bind getRm_cong (fun _ => CongM.bind getA_cong (fun a => push_cong a))
  case PHP =>
    simp only [exec]
    change CongM (getField (fun n : Nes => n.rm) >>= fun _ =>
      getField (fun n : Nes => n.p) >>= fun p => push (p ||| B ||| U))
    exact CongM.bind getRm_cong (fun _ => CongM.bind getP_cong (fun p => push_cong _))
  case PLA =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => do
      let s ← pullS
      let _ ← rd (← get).pc
      setA (← rd s))
    · intros; rfl
    · intro _
      apply CongM.bind pullS_cong
      intro s
      apply CongM.getBindField (fun n => n.pc) (fun pc => do
        let _ ← rd pc
        setA (← rd s))
      · intros; rfl
      · intro pc
        apply CongM.bind (rd_cong _)
        intro _
        apply CongM.bind (rd_cong _)
        intro a
        exact setA_cong a
  case PLP =>
    simp only [exec]
    apply CongM.getBindField (fun n => n.rm) (fun _ => do
      let s ← pullS
      let _ ← rd (← get).pc
      let p ← rd s
      modP fun _ => p &&& 0xCF)
    · intros; rfl
    · intro _
      apply CongM.bind pullS_cong
      intro s
      apply CongM.getBindField (fun n => n.pc) (fun pc => do
        let _ ← rd pc
        let p ← rd s
        modP fun _ => p &&& 0xCF)
      · intros; rfl
      · intro pc
        apply CongM.bind (rd_cong _)
        intro _
        apply CongM.bind (rd_cong _)
        intro p
        exact modP_cong _
  case SAX =>
    simp only [exec]
    change CongM (getField (fun n : Nes => n.rm) >>= fun _ => getTa >>= fun ta =>
      getField (fun n : Nes => n.a) >>= fun a =>
        getField (fun n : Nes => n.x) >>= fun x => wr ta (a &&& x))
    exact CongM.bind getRm_cong (fun _ => CongM.bind getTa_cong (fun ta =>
      CongM.bind getA_cong (fun a => CongM.bind getX_cong (fun x => wr_cong _ _))))
  case DCP =>
    simp only [exec]
    change CongM (getField (fun n : Nes => n.rm) >>= fun _ => getTa >>= fun ta =>
      getField (fun n : Nes => n.rm) >>= fun m => do
        wr ta m
        let r := m - 1
        let a ← getField (fun n : Nes => n.a)
        cmp a r
        wr ta r
        setRm r)
    exact CongM.bind getRm_cong (fun _ => withTaRm_cong _ (by
      intro ta m
      apply CongM.bind (wr_cong ta m)
      intro _
      change CongM (getField (fun n : Nes => n.a) >>= fun a => do
        cmp a (m - 1)
        wr ta (m - 1)
        setRm (m - 1))
      exact CongM.bind getA_cong (fun a =>
        CongM.bind (cmp_cong a (m - 1)) (fun _ =>
          CongM.bind (wr_cong ta (m - 1)) (fun _ => setRm_cong _)))))
  case ISC =>
    simp only [exec]
    change CongM (getField (fun n : Nes => n.rm) >>= fun _ => getTa >>= fun ta =>
      getField (fun n : Nes => n.rm) >>= fun m => do
        wr ta m
        let r := m + 1
        adc (r ^^^ 0xFF)
        wr ta r
        setRm r)
    exact CongM.bind getRm_cong (fun _ => withTaRm_cong _ (by
      intro ta m
      apply CongM.bind (wr_cong ta m)
      intro _
      exact CongM.bind (adc_cong ((m + 1) ^^^ 0xFF)) (fun _ =>
        CongM.bind (wr_cong ta (m + 1)) (fun _ => setRm_cong _))))
  case SLO =>
    simp only [exec]
    change CongM (getField (fun n : Nes => n.rm) >>= fun _ => getTa >>= fun ta =>
      getField (fun n : Nes => n.rm) >>= fun m => do
        wr ta m
        let r := m <<< 1
        modP (setFlag · C (m &&& 0x80 != 0))
        setA ((← get).a ||| r)
        wr ta r
        setRm r)
    apply CongM.bind getRm_cong
    intro _
    apply withTaRm_cong
    intro ta m
    apply CongM.bind (wr_cong ta m)
    intro _
    apply CongM.bind (modP_cong _)
    intro _
    change CongM (getField (fun n : Nes => n.a) >>= fun a => do
      setA (a ||| (m <<< 1))
      wr ta (m <<< 1)
      setRm (m <<< 1))
    exact CongM.bind getA_cong (fun a =>
      CongM.bind (setA_cong _) (fun _ =>
        CongM.bind (wr_cong _ _) (fun _ => setRm_cong _)))
  case SRE =>
    simp only [exec]
    change CongM (getField (fun n : Nes => n.rm) >>= fun _ => getTa >>= fun ta =>
      getField (fun n : Nes => n.rm) >>= fun m => do
        wr ta m
        let r := m >>> 1
        modP (setFlag · C (m &&& 0x01 != 0))
        setA ((← get).a ^^^ r)
        wr ta r
        setRm r)
    apply CongM.bind getRm_cong
    intro _
    apply withTaRm_cong
    intro ta m
    apply CongM.bind (wr_cong ta m)
    intro _
    apply CongM.bind (modP_cong _)
    intro _
    change CongM (getField (fun n : Nes => n.a) >>= fun a => do
      setA (a ^^^ (m >>> 1))
      wr ta (m >>> 1)
      setRm (m >>> 1))
    exact CongM.bind getA_cong (fun a =>
      CongM.bind (setA_cong _) (fun _ =>
        CongM.bind (wr_cong _ _) (fun _ => setRm_cong _)))
  case RLA =>
    simp only [exec]
    change CongM (getField (fun n : Nes => n.rm) >>= fun _ => getTa >>= fun ta =>
      getField (fun n : Nes => n.rm) >>= fun m => do
        wr ta m
        let r := (if (← flag C) then (1 : UInt8) else 0) ||| (m <<< 1)
        modP (setFlag · C (m &&& 0x80 != 0))
        setA ((← get).a &&& r)
        wr ta r
        setRm r)
    apply CongM.bind getRm_cong
    intro _
    apply withTaRm_cong
    intro ta m
    apply CongM.bind (wr_cong ta m)
    intro _
    apply CongM.bind (flag_cong C)
    intro c
    apply CongM.bind (modP_cong _)
    intro _
    change CongM (getField (fun n : Nes => n.a) >>= fun a => do
      setA (a &&& ((if c then (1 : UInt8) else 0) ||| (m <<< 1)))
      wr ta ((if c then (1 : UInt8) else 0) ||| (m <<< 1))
      setRm ((if c then (1 : UInt8) else 0) ||| (m <<< 1)))
    exact CongM.bind getA_cong (fun a =>
      CongM.bind (setA_cong _) (fun _ =>
        CongM.bind (wr_cong _ _) (fun _ => setRm_cong _)))
  case RRA =>
    simp only [exec]
    change CongM (getField (fun n : Nes => n.rm) >>= fun _ => getTa >>= fun ta =>
      getField (fun n : Nes => n.rm) >>= fun m => do
        wr ta m
        let c0 := m &&& 0x01 != 0
        let r := (if (← flag C) then (0x80 : UInt8) else 0) ||| (m >>> 1)
        modP (setFlag · C c0)
        adc r
        wr ta r
        setRm r)
    apply CongM.bind getRm_cong
    intro _
    apply withTaRm_cong
    intro ta m
    apply CongM.bind (wr_cong ta m)
    intro _
    apply CongM.bind (flag_cong C)
    intro c
    apply CongM.bind (modP_cong _)
    intro _
    exact CongM.bind (adc_cong _) (fun _ =>
      CongM.bind (wr_cong _ _) (fun _ => setRm_cong _))
  case SHA =>
    simp only [exec]
    change CongM (getField (fun n : Nes => n.rm) >>= fun _ => getTa >>= fun ta =>
      getField (fun n : Nes => n.a) >>= fun a =>
        getField (fun n : Nes => n.x) >>= fun x =>
          wr ta (a &&& x &&& ((ta >>> 8).toUInt8 + 1)))
    exact CongM.bind getRm_cong (fun _ => CongM.bind getTa_cong (fun ta =>
      CongM.bind getA_cong (fun a => CongM.bind getX_cong (fun x => wr_cong _ _))))
  case SHX =>
    simp only [exec]
    change CongM (getField (fun n : Nes => n.rm) >>= fun _ => getTa >>= fun ta =>
      getField (fun n : Nes => n.x) >>= fun x =>
        let v := x &&& ((ta >>> 8).toUInt8 + 1)
        wr ((v.toUInt16 <<< 8) ||| (ta &&& 0xFF)) v)
    exact CongM.bind getRm_cong (fun _ => CongM.bind getTa_cong (fun ta =>
      CongM.bind getX_cong (fun x => wr_cong _ _)))
  case SHY =>
    simp only [exec]
    change CongM (getField (fun n : Nes => n.rm) >>= fun _ => getTa >>= fun ta =>
      getField (fun n : Nes => n.y) >>= fun y =>
        let v := y &&& ((ta >>> 8).toUInt8 + 1)
        wr ((v.toUInt16 <<< 8) ||| (ta &&& 0xFF)) v)
    exact CongM.bind getRm_cong (fun _ => CongM.bind getTa_cong (fun ta =>
      CongM.bind getY_cong (fun y => wr_cong _ _)))
  case TAS =>
    simp only [exec]
    change CongM (getField (fun n : Nes => n.rm) >>= fun _ => getTa >>= fun ta =>
      getField (fun n : Nes => n.a) >>= fun a =>
        getField (fun n : Nes => n.x) >>= fun x => do
          let s := a &&& x
          modify fun n => { n with s := s }
          wr ta (s &&& ((ta >>> 8).toUInt8 + 1)))
    apply CongM.bind getRm_cong
    intro _
    apply CongM.bind getTa_cong
    intro ta
    apply CongM.bind getA_cong
    intro a
    apply CongM.bind getX_cong
    intro x
    apply CongM.bind (by apply CongM.modify; intro n; rfl)
    intro _
    exact wr_cong _ _

end NesMario
