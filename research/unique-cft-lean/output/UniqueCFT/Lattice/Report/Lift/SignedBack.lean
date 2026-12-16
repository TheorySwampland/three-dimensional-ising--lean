module

public import UniqueCFT.Lattice.Report.Lift.FiniteBack
public import UniqueCFT.Lattice.Report.Projection.Instrument
public import UniqueCFT.Lattice.Report.Projection.Shift

/-! Replace one fine letter by a signed kernel, retaining the exact
likelihood of all its companions. This is a finite signed numerator
divided by the ordinary positive evidence for the coarse record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter Coupling Lift Radial
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {i : P.menu.I} {n : ℕ} {w : Weight} {a : P.menu.A} {μ : FieldLaw}
    {K : Kernel P.menu.A} {hn : 0 < n} {Δ : ℝ} {r : ℕ → ℝ}

namespace Projection

def insertAt (μ : FieldLaw) (K : Kernel P.menu.A) (k : Site) (J : Finset Site)
    (z : Site → P.menu.A) (L : Signed P i) :=
  ∫ X, L.val (z k) (Coupling.shift (latticePoint 1 k) X) *
    Lift.record K (J.erase k) z X ∂μ.toMeasure

theorem score_mean_at (hμ : IsSubsequentialScalingLimit ν p r μ) (h : Fixed P i μ n hn Δ K)
    {J : Finset Site} {k : Site} (hk : k ∈ J) (L : Signed P i) (z : Site → P.menu.A) :
    mean μ K J z (shiftLp hμ (latticePoint 1 k) (L.score h (z k))) =
      insertAt μ K k J z L / mass μ K J z := by
  let q := shift_preserving hμ (latticePoint 1 k)
  rw [mean,insertAt]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving (L.score h (z k)) q,
    q.quasiMeasurePreserving.ae_eq_comp (L.score_ae h (z k))] with X hX he
  have hx : shiftLp hμ (latticePoint 1 k) (L.score h (z k)) X =
      L.scoreFn K (z k) (Coupling.shift (latticePoint 1 k) X) := hX.trans he
  have hm : Lift.record K J z X =
      (K (Coupling.shift (latticePoint 1 k) X)).mass (z k) *
        Lift.record K (J.erase k) z X := (Finset.mul_prod_erase _ _ hk).symm
  rw [hx,hm,Signed.scoreFn,←mul_assoc,div_mul_cancel₀ _ ((K _).positive _).ne']

theorem response_shift_gap (h : Fixed P i μ n hn Δ K) (L : Signed P i) (k : Site) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (J : Finset Site), box m ⊆ J → k ∈ J →
      ∀ z : Site → P.menu.A,
        |insertAt μ K k J z L / mass μ K J z - response h L (Projection.shift k z)| ≤
          C * ratio^(m+1) := by
  obtain ⟨_,_,_,hμ,_⟩ := h.realized
  obtain ⟨_,_,_,hL⟩ := h.support
  have hv : Bornology.IsBounded (region P i) := Metric.isBounded_ball
  have hv' : Bornology.IsBounded ((fun x => x + latticePoint 1 k) '' region P i) := by
    obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp hv
    refine isBounded_iff_forall_norm_le.mpr ⟨B+‖latticePoint 1 k‖,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (norm_add_le _ _).trans (add_le_add_left (hB _ hx) _)
  obtain ⟨B,hB⟩ := physical_uniform h _ hv'
  let q := fun b => shiftLp hμ (latticePoint 1 k) (L.score h b)
  let C := ∑ b, ‖q b‖
  have hc : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨B*C,mul_nonneg hB.nonneg hc,?_⟩
  intro m J hm hk z
  have hu := L.score_region h (z k)
  have ht := hB.gap (shiftLp_local hμ _ hu) (x := z) (y := z) hm (fun _ _ => rfl)
  rw [score_mean_at hμ h hk,posterior_shift hμ hL (physical_uniform h) hv hu k,
    Function.comp_apply] at ht
  rw [response,show Projection.shift k z 0 = z k by rw [Projection.shift,add_zero]]
  exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show ‖q (z k)‖ ≤ C from Finset.single_le_sum (fun b _ => norm_nonneg (q b))
      (Finset.mem_univ _)) hB.nonneg) (pow_nonneg ratio_pos.le _))

end Projection

namespace Lift

def signedBack (μ : FieldLaw) (K : Kernel P.menu.A) (D : Step P n w a) (u : Space P.menu.A)
    (O : Finset Site) (x : Site → P.menu.A) (L : Projection.Signed P i) (k : Site) :=
  (∑ z : ↥(cells n O) → P.menu.A, Projection.insertAt μ K k (cells n O) (Update.fill _ a z) L *
    factor D u O x (Update.fill _ a z)) /
      weighted D u O x (priorMass μ K a (cells n O)) (fun _ => 1)

end Lift
end UniqueCFT.Report
end
