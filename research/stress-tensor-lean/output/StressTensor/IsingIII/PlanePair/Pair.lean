module

public import StressTensor.IsingIII.PlanePair.Cluster
public import StressTensor.IsingIII.PlanePair.Shift.Main
public import StressTensor.IsingIII.PlanePair.Cyclic.Word

/-! # Adjoining magnetic factors at two different times -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.PlanePair

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open UniqueCFT.Diamond.Domain.Magnetic
open UniqueCFT.Entropy.Planar

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))

variable {P : GNS.space R →L[ℂ] GNS.space R} {δ : ℝ}

theorem far_commute_word (s : ℝ) (v : Plane.trials) (m : ℕ)
    (w : List (GNS.space R →L[ℂ] GNS.space R)) (hw : ∀ A ∈ w, A ∈ letters M hμ δ) :
    ∀ᶠ r : ℝ in atTop, Commute w.prod (timeCut M hμ s (Plane.moveTrial (far r) v) m) := by
  induction w with
  | nil => exact Eventually.of_forall fun _ => Commute.one_left _
  | cons A w ih =>
    obtain ⟨t,u,n,_,rfl⟩ := hw A List.mem_cons_self
    filter_upwards [far_commute M hμ t s u v n m,
      ih (fun B hB => hw B (List.mem_cons_of_mem _ hB))] with r ha hb
    rw [List.prod_cons]
    exact ha.mul_left hb

theorem shifted_pair (y : Plane.Place) (t s : ℝ) (v : Plane.trials) (m : ℕ) :
    (timeCut M hμ t (Plane.moveTrial y v) m * timeCut M hμ s (Plane.moveTrial y v) m)
        (GNS.vacuum R) =
      GNS.translation R (Plane.join 0 y)
        ((timeCut M hμ t v m * timeCut M hμ s v m) (GNS.vacuum R)) := by
  rw [← shift_timeCut, ← shift_timeCut, ← map_mul,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, ← GNS.translationUnitary_neg,
    GNS.translationUnitary_vacuum, GNS.translationUnitary_apply]

private theorem reorder {E : Type*} [Semigroup E] (A B C D W : E)
    (hbc : Commute C B) (hwb : Commute W B) (hwd : Commute W D) :
    A * B * (C * D) * W = A * C * W * (B * D) := by
  calc
    _ = A * (B * C) * D * W := by simp only [mul_assoc]
    _ = A * (C * B) * D * W := by rw [hbc.eq]
    _ = A * C * ((B * D) * W) := by simp only [mul_assoc]
    _ = A * C * (W * (B * D)) := by rw [(hwb.mul_right hwd).eq]
    _ = _ := by rw [mul_assoc (A * C)]

/-- Insert one remote auxiliary factor at each time, commute them past
the intervening letters and then remove both by spatial clustering. -/
theorem CommutesSeparated.adjoin_pair (hc : CommutesSeparated M hμ P)
    (ht : ∀ t, Commute P ((Edge.clock R).U t))
    (t s : ℝ) (v : Plane.trials) (m : ℕ)
    (hn : ⟪GNS.vacuum R, (timeCut M hμ t v m * timeCut M hμ s v m) (GNS.vacuum R)⟫_ℂ ≠ 0)
    (u q : Plane.trials) (j k : ℕ) (w : List (GNS.space R →L[ℂ] GNS.space R))
    (hw : ∀ A ∈ w, A ∈ letters M hμ δ)
    (hp : P (w.prod (GNS.vacuum R)) = w.prod (GNS.vacuum R)) :
    P ((timeCut M hμ t u j * timeCut M hμ s q k * w.prod) (GNS.vacuum R)) =
      (timeCut M hμ t u j * timeCut M hμ s q k * w.prod) (GNS.vacuum R) := by
  apply fixed_of_far hn
  filter_upwards [hc.remote M hμ ht t u v j m, hc.remote M hμ ht s q v k m,
    far_commute M hμ s t q v k m, far_commute_word M hμ t v m w hw,
    far_commute_word M hμ s v m w hw] with r hx hy hab hwb hwd
  rw [← shifted_pair,
    ← mul_apply_eq_comp (timeCut M hμ t u j * timeCut M hμ s q k * w.prod),
    ← reorder _ _ _ _ _ hab hwb hwd,
    mul_apply_eq_comp, ← mul_apply_eq_comp P, (hx.mul_right hy).eq, mul_apply_eq_comp, hp]

end StressTensor.IsingIII.PlanePair
