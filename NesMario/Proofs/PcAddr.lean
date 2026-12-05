import NesMario.Proofs.PcM

/-!
# Exact PC deltas for addressing modes

The table is for `Cpu.addr`, after the opcode fetch. Implied and accumulator modes
read at the current PC without incrementing it. Absolute modes consume two operand
bytes; zero-page, relative, and indirect-indexed modes consume one. Page-crossing
branches do not change this delta.
-/

namespace NesMario

theorem PcM.ite {α : Type} {c : Prop} [Decidable c] {δ : UInt16} {f g : M α}
    (hf : PcM δ f) (hg : PcM δ g) : PcM δ (if c then f else g) := by
  split <;> assumption

def modePcDelta : Mode → UInt16
  | .imp | .acc => 0
  | .imm | .ixr | .ixw | .iyr | .iyw | .iym | .rel
  | .zpr | .zpw | .zxr | .zxw | .zyr | .zyw => 1
  | .abr | .abw | .axm | .axr | .axw | .aym | .ayr | .ayw | .ind => 2

theorem mAbsIdx_pcM (i : UInt8) (fix : Bool) : PcM 2 (mAbsIdx i fix) := by
  have h : PcM (1 + (1 + (0 + 0))) (mAbsIdx i fix) := by
    unfold mAbsIdx
    exact PcM.bind fetch_pcM (fun lo =>
      PcM.bind fetch_pcM (fun hi =>
        PcM.bind (rdM_pcM _) (fun _ =>
          PcM.ite
            (PcM.bind (setTa_pcM _) (fun _ =>
              PcM.ite (rdM_pcM _) (PcM.pure ())))
            (setTa_pcM _))))
  have hd : (1 + (1 + (0 + 0)) : UInt16) = 2 := by decide
  rw [← hd]
  exact h

theorem mIxw_pcM : PcM 1 mIxw := by
  have h : PcM (1 + (0 + (0 + (0 + (0 + 0))))) mIxw := by
    unfold mIxw
    exact PcM.bind fetch_pcM (fun p =>
      PcM.bind (rdM_pcM _) (fun _ =>
        PcM.bind PcM.get (fun n =>
          PcM.bind (rd_pcM _) (fun lo =>
            PcM.bind (rd_pcM _) (fun hi => setTa_pcM _)))))
  simpa using h

theorem mIy_pcM (fix : Bool) : PcM 1 (mIy fix) := by
  have h : PcM (1 + (0 + (0 + (0 + (0 + 0))))) (mIy fix) := by
    unfold mIy
    exact PcM.bind fetch_pcM (fun p =>
      PcM.bind (rd_pcM _) (fun lo =>
        PcM.bind PcM.get (fun n =>
          PcM.bind (rd_pcM _) (fun hi =>
            PcM.bind (rdM_pcM _) (fun _ =>
              PcM.ite
                (PcM.bind (setTa_pcM _) (fun _ =>
                  PcM.ite (rdM_pcM _) (PcM.pure ())))
                (setTa_pcM _))))))
  simpa using h

theorem mZi_pcM (i : UInt8) : PcM 1 (mZi i) := by
  have h : PcM (1 + (0 + 0)) (mZi i) := by
    unfold mZi
    exact PcM.bind fetch_pcM (fun z =>
      PcM.bind (rdM_pcM _) (fun _ => setTa_pcM _))
  simpa using h

/-- Absolute addressing installs the little-endian operand in `ta`. -/
theorem mAbw_ta (n : Nes) :
    (StateT.run mAbw n).2.ta =
      (fetch.run n).1.toUInt16 |||
        ((fetch.run (fetch.run n).2).1.toUInt16 <<< 8) := by
  unfold mAbw
  rw [StateT.run_bind]
  rw [bindId]
  rw [StateT.run_bind]
  rw [bindId]
  simp [setTa, StateT.run, StateT.run_modify, modify, StateT.modifyGet,
    modifyGet, MonadStateOf.modifyGet, MonadState.modifyGet]

theorem addr_abr_ta (n : Nes) :
    (StateT.run (addr .abr) n).2.ta =
      (fetch.run n).1.toUInt16 |||
        ((fetch.run (fetch.run n).2).1.toUInt16 <<< 8) := by
  unfold addr
  rw [StateT.run_bind]
  rw [bindId]
  rw [StateT.run_bind]
  rw [bindId]
  simp [getTa, rdM, setRm, rd, StateT.run, StateT.run_bind, StateT.bind,
    StateT.get, StateT.pure, StateT.run_modify, modify, StateT.modifyGet,
    modifyGet, MonadStateOf.modifyGet, MonadState.modifyGet, MonadState.get,
    getThe, MonadStateOf.get, instMonadStateOfMonadStateOf,
    instMonadStateOfStateTOfMonad, Bind.bind, Pure.pure, Functor.map,
    bindId, pureId, mapId, mAbw_ta]
  exact mAbw_ta n

theorem addr_abr_pcM : PcM 2 (addr .abr) := by
  have h : PcM (2 + (0 + 0)) (addr .abr) := by
    unfold addr
    exact PcM.bind mAbw_pcM (fun _ =>
      PcM.bind getTa_pcM (fun ta => rdM_pcM ta))
  simpa using h

theorem addr_abw_pcM : PcM 2 (addr .abw) := mAbw_pcM

theorem addr_acc_pcM : PcM 0 (addr .acc) := by
  have h : PcM (0 + 0) (addr .acc) := by
    unfold addr
    exact PcM.bind PcM.get (fun n => rdM_pcM n.pc)
  simpa using h

theorem addr_axm_pcM : PcM 2 (addr .axm) := by
  have h : PcM (0 + (2 + (0 + 0))) (addr .axm) := by
    unfold addr
    exact PcM.bind PcM.get (fun n =>
      PcM.bind (mAbsIdx_pcM n.x false) (fun _ =>
        PcM.bind getTa_pcM (fun ta => rdM_pcM ta)))
  simpa using h

theorem addr_axr_pcM : PcM 2 (addr .axr) := by
  have h : PcM (0 + 2) (addr .axr) := by
    unfold addr
    exact PcM.bind PcM.get (fun n => mAbsIdx_pcM n.x true)
  simpa using h

theorem addr_axw_pcM : PcM 2 (addr .axw) := by
  have h : PcM (0 + 2) (addr .axw) := by
    unfold addr
    exact PcM.bind PcM.get (fun n => mAbsIdx_pcM n.x false)
  simpa using h

theorem addr_aym_pcM : PcM 2 (addr .aym) := by
  have h : PcM (0 + (2 + (0 + 0))) (addr .aym) := by
    unfold addr
    exact PcM.bind PcM.get (fun n =>
      PcM.bind (mAbsIdx_pcM n.y false) (fun _ =>
        PcM.bind getTa_pcM (fun ta => rdM_pcM ta)))
  simpa using h

theorem addr_ayr_pcM : PcM 2 (addr .ayr) := by
  have h : PcM (0 + 2) (addr .ayr) := by
    unfold addr
    exact PcM.bind PcM.get (fun n => mAbsIdx_pcM n.y true)
  simpa using h

theorem addr_ayw_pcM : PcM 2 (addr .ayw) := by
  have h : PcM (0 + 2) (addr .ayw) := by
    unfold addr
    exact PcM.bind PcM.get (fun n => mAbsIdx_pcM n.y false)
  simpa using h

theorem addr_imm_pcM : PcM 1 (addr .imm) := by
  have h : PcM (1 + 0) (addr .imm) := by
    unfold addr
    exact PcM.bind fetch_pcM (fun v => setRm_pcM v)
  simpa using h

theorem addr_imp_pcM : PcM 0 (addr .imp) := by
  have h : PcM (0 + 0) (addr .imp) := by
    unfold addr
    exact PcM.bind PcM.get (fun n => rdM_pcM n.pc)
  simpa using h

theorem addr_ind_pcM : PcM 2 (addr .ind) := by
  have h : PcM (1 + (1 + (0 + (0 + 0)))) (addr .ind) := by
    unfold addr
    exact PcM.bind fetch_pcM (fun lo =>
      PcM.bind fetch_pcM (fun hi =>
        PcM.bind (rd_pcM _) (fun l =>
          PcM.bind (rd_pcM _) (fun h => setTa_pcM _))))
  simpa using h

theorem addr_ixr_pcM : PcM 1 (addr .ixr) := by
  have h : PcM (1 + (0 + 0)) (addr .ixr) := by
    unfold addr
    exact PcM.bind mIxw_pcM (fun _ =>
      PcM.bind getTa_pcM (fun ta => rdM_pcM ta))
  simpa using h

theorem addr_ixw_pcM : PcM 1 (addr .ixw) := by
  unfold addr
  exact mIxw_pcM

theorem addr_iym_pcM : PcM 1 (addr .iym) := by
  have h : PcM (1 + (0 + 0)) (addr .iym) := by
    unfold addr
    exact PcM.bind (mIy_pcM false) (fun _ =>
      PcM.bind getTa_pcM (fun ta => rdM_pcM ta))
  simpa using h

theorem addr_iyr_pcM : PcM 1 (addr .iyr) := by
  unfold addr
  exact mIy_pcM true

theorem addr_iyw_pcM : PcM 1 (addr .iyw) := by
  unfold addr
  exact mIy_pcM false

theorem addr_rel_pcM : PcM 1 (addr .rel) := by
  have h : PcM (1 + 0) (addr .rel) := by
    unfold addr
    exact PcM.bind fetch_pcM (fun o => setTa_pcM _)
  simpa using h

theorem addr_zpr_pcM : PcM 1 (addr .zpr) := by
  have h : PcM (1 + (0 + (0 + 0))) (addr .zpr) := by
    unfold addr
    exact PcM.bind fetch_pcM (fun v =>
      PcM.bind (setTa_pcM _) (fun _ =>
        PcM.bind getTa_pcM (fun ta => rdM_pcM ta)))
  simpa using h

theorem addr_zpw_pcM : PcM 1 (addr .zpw) := by
  have h : PcM (1 + 0) (addr .zpw) := by
    unfold addr
    exact PcM.bind fetch_pcM (fun v => setTa_pcM _)
  simpa using h

theorem addr_zxr_pcM : PcM 1 (addr .zxr) := by
  have h : PcM (0 + (1 + (0 + 0))) (addr .zxr) := by
    unfold addr
    exact PcM.bind PcM.get (fun n =>
      PcM.bind (mZi_pcM n.x) (fun _ =>
        PcM.bind getTa_pcM (fun ta => rdM_pcM ta)))
  simpa using h

theorem addr_zxw_pcM : PcM 1 (addr .zxw) := by
  have h : PcM (0 + 1) (addr .zxw) := by
    unfold addr
    exact PcM.bind PcM.get (fun n => mZi_pcM n.x)
  simpa using h

theorem addr_zyr_pcM : PcM 1 (addr .zyr) := by
  have h : PcM (0 + (1 + (0 + 0))) (addr .zyr) := by
    unfold addr
    exact PcM.bind PcM.get (fun n =>
      PcM.bind (mZi_pcM n.y) (fun _ =>
        PcM.bind getTa_pcM (fun ta => rdM_pcM ta)))
  simpa using h

theorem addr_zyw_pcM : PcM 1 (addr .zyw) := by
  have h : PcM (0 + 1) (addr .zyw) := by
    unfold addr
    exact PcM.bind PcM.get (fun n => mZi_pcM n.y)
  simpa using h

theorem addr_pcM (m : Mode) : PcM (modePcDelta m) (addr m) := by
  cases m
  · exact addr_abr_pcM
  · exact addr_abw_pcM
  · exact addr_acc_pcM
  · exact addr_axm_pcM
  · exact addr_axr_pcM
  · exact addr_axw_pcM
  · exact addr_aym_pcM
  · exact addr_ayr_pcM
  · exact addr_ayw_pcM
  · exact addr_imm_pcM
  · exact addr_imp_pcM
  · exact addr_ind_pcM
  · exact addr_ixr_pcM
  · exact addr_ixw_pcM
  · exact addr_iym_pcM
  · exact addr_iyr_pcM
  · exact addr_iyw_pcM
  · exact addr_rel_pcM
  · exact addr_zpr_pcM
  · exact addr_zpw_pcM
  · exact addr_zxr_pcM
  · exact addr_zxw_pcM
  · exact addr_zyr_pcM
  · exact addr_zyw_pcM

end NesMario
