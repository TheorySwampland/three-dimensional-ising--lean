module

public import UniqueCFT.Lattice.Curve.MeasuredAverage
public import UniqueCFT.Lattice.Strip.Window.Mixed.Upper

/-! Separated measured windows have a placement-independent bound
on a tail of the mesh. The outer tests need only work at each fixed
placement separately. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep Entropy.Sweep.Curve Filter MeasureTheory Set
open Kosaki Mutual PulseWord.Algebra QFTModel.Ising3D

variable {ν : CriticalState} {N : ℕ → ℝ} {A L B R : Set ℂ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q : VonNeumannAlgebra H}

def MeasuredOuter (ν : CriticalState) (N : ℕ → ℝ) (A L B R : Set ℂ)
    (Ω : H) (P Q : VonNeumannAlgebra H) : Prop :=
  ∀ ω : Circle × ℂ, ω.2 ∈ cell →
    ∀ (ha : ∀ n, Disjoint (sampled N ω A n) (sampled N ω L n))
      (hb : ∀ n, Disjoint (sampled N ω B n) (sampled N ω R n))
      (hd : ∀ n, Disjoint (sampled N ω A n ∪ sampled N ω L n)
        (sampled N ω B n ∪ sampled N ω R n)),
      OuterComparison (fun n => mixedJoint (planeLaw ν) (ha n) (hb n) (hd n)) (resolvent Ω P Q)

theorem MeasuredOuter.upper (h : MeasuredOuter ν N A L B R Ω P Q)
    (hf : FiniteInfo Ω P Q) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < N n)
    (ha : Window A) (hl : Window L) (hb : Window B) (hr : Window R)
    (h₁ : Disjoint A L) (h₂ : Disjoint B R)
    (hd : Disjoint (closure (A ∪ L)) (closure (B ∪ R))) :
    ∀ x > mutualInfo Ω P Q, ∀ᶠ n in atTop,
      measuredMean (planeLaw ν) (N n) A L B R < x := by
  obtain ⟨δ,hδ,hg⟩ := sampled_separated hp (ha.union hl) (hb.union hr) hd
  have hs (ω : Circle × ℂ) (n : ℕ) :
      PlaneSeparated (Metric.diam (A ∪ L)) δ (N n)⁻¹ ω
        (sampled N ω A n ∪ sampled N ω L n) (sampled N ω B n ∪ sampled N ω R n) := by
    rw [← sampled_union hp ha hl,← sampled_union hp hb hr]
    exact hg ω n
  let hdA := sampled_disjoint hp ha hl h₁
  let hdB := sampled_disjoint hp hb hr h₂
  let hd' := fun ω n => (hs ω n).disjoint hδ
  obtain ⟨η,C,hη,_,hc⟩ := exists_planeSeparatedBound ν (Metric.diam (A ∪ L)) hδ
  intro x hx
  refine StripWindow.average_upper (M := Real.log C)
    (fun n => measuredSample_integrable (planeLaw ν) (hp n) ha hl hb hr) ?_ ?_ hx
  · filter_upwards [hN.inv_tendsto_atTop.eventually_le_const hη] with n hn
    exact ae_of_all _ fun ω => hc.mixedInfo_le (inv_pos.mpr (hp n)) hn (hs ω n)
      (hdA ω n) (hdB ω n) (hd' ω n)
  intro z hz
  filter_upwards [ae_mem_cell] with ω hω
  exact StripWindow.Mixed.upper (hdA ω) (hdB ω) (hd' ω)
    (h ω hω (hdA ω) (hdB ω) (hd' ω)) hf hδ hN.inv_tendsto_atTop
    (.of_forall fun n => inv_pos.mpr (hp n)) (.of_forall (hs ω)) hz

end UniqueCFT.ContactTransfer
end
