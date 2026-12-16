module

public import UniqueCFT.Lattice.Curve.MeasuredSite
public import UniqueCFT.Lattice.Strip.Window.Mixed.Lower
public import UniqueCFT.Lattice.Strip.Window.Average
public import UniqueCFT.Entropy.Curve.Measured

/-! Average lower bounds for measured systems in given windows.
The placement is fixed while constructing the interior tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep Entropy.Sweep.Curve Filter MeasureTheory Set
open Kosaki Mutual PulseWord.Algebra QFTModel.Ising3D

variable {ν : CriticalState} {N : ℕ → ℝ} {A L B R : Set ℂ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q : VonNeumannAlgebra H}

/-- An interior test at each placement in the fundamental cell. -/
def MeasuredInner (ν : CriticalState) (N : ℕ → ℝ) (A L B R : Set ℂ)
    (Ω : H) (P Q : VonNeumannAlgebra H) : Prop :=
  ∀ ω : Circle × ℂ, ω.2 ∈ cell →
    ∀ (ha : ∀ n, Disjoint (sampled N ω A n) (sampled N ω L n))
      (hb : ∀ n, Disjoint (sampled N ω B n) (sampled N ω R n))
      (hd : ∀ n, Disjoint (sampled N ω A n ∪ sampled N ω L n)
        (sampled N ω B n ∪ sampled N ω R n)),
      InnerComparison (fun n => mixedJoint (planeLaw ν) (ha n) (hb n) (hd n)) (resolvent Ω P Q)

theorem MeasuredInner.lower (h : MeasuredInner ν N A L B R Ω P Q) (hΩ : ‖Ω‖ = 1)
    (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < N n)
    (ha : Window A) (hl : Window L) (hb : Window B) (hr : Window R)
    (h₁ : Disjoint A L) (h₂ : Disjoint B R)
    (hd : Disjoint (closure (A ∪ L)) (closure (B ∪ R))) :
    FiniteInfo Ω P Q ∧ ∀ x < mutualInfo Ω P Q, ∀ᶠ n in atTop,
      x < measuredMean (planeLaw ν) (N n) A L B R := by
  obtain ⟨δ,hδ,hg⟩ := sampled_separated hp (ha.union hl) (hb.union hr) hd
  have hs (ω : Circle × ℂ) (n : ℕ) :
      PlaneSeparated (Metric.diam (A ∪ L)) δ (N n)⁻¹ ω
        (sampled N ω A n ∪ sampled N ω L n) (sampled N ω B n ∪ sampled N ω R n) := by
    rw [← sampled_union hp ha hl,← sampled_union hp hb hr]
    exact hg ω n
  let hdA := sampled_disjoint hp ha hl h₁
  let hdB := sampled_disjoint hp hb hr h₂
  let hd' := fun ω n => (hs ω n).disjoint hδ
  have ht (ω : Circle × ℂ) (hω : ω.2 ∈ cell) :=
    StripWindow.Mixed.lower hΩ (hdA ω) (hdB ω) (hd' ω)
      (h ω hω (hdA ω) (hdB ω) (hd' ω)) hδ hN.inv_tendsto_atTop
      (.of_forall fun n => inv_pos.mpr (hp n)) (.of_forall (hs ω))
  obtain ⟨ω,hω⟩ := ae_mem_cell.exists
  refine ⟨(ht ω hω).1,fun x hx => StripWindow.average_lower (M := 0)
    (fun n => measuredSample_integrable (planeLaw ν) (hp n) ha hl hb hr) ?_ ?_ hx⟩
  · refine .of_forall fun n => ae_of_all _ fun v => ?_
    have hpos := mixedJoint_posSemidef (planeLaw ν) (hdA v n) (hdB v n) (hd' v n)
    have hz := info_nonneg hpos (trace_mixedJoint _ _ _ _)
    rw [info_mixedJoint] at hz
    exact hz
  exact fun y hy => ae_mem_cell.mono fun v hv => (ht v hv).2 y hy

end UniqueCFT.ContactTransfer
end
