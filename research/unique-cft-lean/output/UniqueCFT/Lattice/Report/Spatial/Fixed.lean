module

public import UniqueCFT.Lattice.Report.Spatial.Update
public import UniqueCFT.Lattice.Report.Lift.Invariant
import Mathlib.Tactic.Linarith

/-! The calibrated fixed point inherits the symmetries of the menu.
At every iteration from the unperturbed sensor the gain is a single
number, so no invariance assumption on the gain functional is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial

open MeasureTheory Filter QFTModel.Ising3D Coupling Lift _root_.UniqueCFT.Report.Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {g : Motion} {φ : Equiv.Perm P.menu.A} {μ : FieldLaw}
    {w : Weight} {a : P.menu.A} {D : Step P n w a} {Δ : ℝ} {good : ℕ → Prop}
    {K : Kernel P.menu.A}

private theorem approximate (h : Sound D μ Δ good) (hg : Symmetric P g φ)
    (hn : Odd n) (hk : Eligible P D.slot μ K) (hf : step D μ Δ K =ᵐ[μ.toMeasure] K)
    (j : ℕ) :
    ∃ F : Sensor P.menu.A, Eligible P D.slot μ F.read ∧ Invariant g φ F.read ∧
      Within P μ K F.read (Restart.error j) := by
  induction j with
  | zero =>
    rw [Restart.error,pow_zero,mul_one]
    exact ⟨_,eligible_rule P D.slot μ,hg.sensor _,Within.two _ _ _ _⟩
  | succ j ih =>
    obtain ⟨F,hF,hi,hw⟩ := ih
    obtain ⟨r,_,hr,hu⟩ := h.supported
    obtain ⟨hc,hl,hp,he⟩ := h.stay hF
    refine ⟨⟨step D μ Δ F.read,hc⟩,⟨(hu hF).mono hr.le,?_,hp,
      he.trans_lt (half_lt_self P.menu.room)⟩,hg.after hn D.slot D.positive Δ _ hi,?_⟩
    · exact fun X b => (show 3/4*P.menu.floor ≤ P.menu.floor by
        linarith only [P.menu.pos]).trans (hl X b)
    rw [Restart.error_succ]
    exact (h.contract hk hF hw (Restart.error_pos j).le).congr hf EventuallyEq.rfl

private theorem change_bound (hg : MeasurePreserving g.rigid.sample μ.toMeasure μ.toMeasure)
    {F : Kernel P.menu.A} {d r s : ℝ} (hk : Local K r) (hF : Local F s)
    (hi : Invariant g φ F) (hw : Within P μ K F d) (hd : 0 < d) (b : P.menu.A) :
    (∫ X, |(K (g.rigid.sample X)).mass (φ b) - (K X).mass b| ∂μ.toMeasure) ≤ d + d := by
  let f (b : P.menu.A) (X : TemperedField) := |(K X).mass b - (F X).mass b|
  have hm (b) : Integrable (f b) μ.toMeasure :=
    ((hk.integrable μ b).sub (hF.integrable μ b)).abs
  have hh : (∫ X, f (φ b) (g.rigid.sample X) ∂μ.toMeasure) =
      ∫ X, f (φ b) X ∂μ.toMeasure := by
    have he := integral_map hg.measurable.aemeasurable
      (hg.map_eq.symm ▸ (hm (φ b)).aestronglyMeasurable)
    rw [hg.map_eq] at he
    exact he.symm
  refine le_trans (b := ∫ X, f (φ b) (g.rigid.sample X) + f b X ∂μ.toMeasure)
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      ((hg.integrable_comp_of_integrable (hm (φ b))).add (hm b)) (.of_forall fun X => ?_)) ?_
  · dsimp only [f]
    rw [hi,abs_sub_comm ((K X).mass b)]
    exact abs_sub_le _ _ _
  have hi' : Integrable (fun X => f (φ b) (g.rigid.sample X)) μ.toMeasure :=
    hg.integrable_comp_of_integrable (hm (φ b))
  rw [integral_add hi' (hm b),hh]
  exact add_le_add (hw.absolute hk hF hd _) (hw.absolute hk hF hd _)

theorem Symmetric.fixed (hg : Symmetric P g φ) (hn : Odd n) (h : Sound D μ Δ good)
    (hk : Eligible P D.slot μ K) (hf : step D μ Δ K =ᵐ[μ.toMeasure] K) :
    ∀ᵐ X ∂μ.toMeasure, ∀ b, (K (g.rigid.sample X)).mass (φ b) = (K X).mass b := by
  obtain ⟨s,hs⟩ := h.sample
  have hp := g.rigid.preserving hs.field
  rw [ae_all_iff]
  intro b
  have he : (∫ X, |(K (g.rigid.sample X)).mass (φ b) - (K X).mass b| ∂μ.toMeasure) ≤ 0 := by
    have ht := Restart.error_limit.add Restart.error_limit
    rw [zero_add] at ht
    refine ge_of_tendsto ht (.of_forall fun j => ?_)
    obtain ⟨F,hF,hi,hw⟩ := approximate h hg hn hk hf j
    exact change_bound hp hk.support hF.support hi hw (Restart.error_pos j) b
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
    (((hp.integrable_comp_of_integrable (hk.support.integrable μ (φ b))).sub
      (hk.support.integrable μ b)).abs)).mp
      (le_antisymm he (integral_nonneg fun _ => abs_nonneg _))
  filter_upwards [hz] with X hX
  exact sub_eq_zero.mp (abs_eq_zero.mp hX)

end UniqueCFT.Report.Spatial
end
