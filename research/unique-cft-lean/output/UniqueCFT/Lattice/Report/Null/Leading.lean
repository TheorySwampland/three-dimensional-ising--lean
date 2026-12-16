module

public import UniqueCFT.Lattice.Report.Null.Series
public import UniqueCFT.Lattice.Report.Null.TensorRapid
public import UniqueCFT.Lattice.Report.Null.Layer
import Mathlib.Tactic.Abel

/-! At leading order the lifted series telescopes. Membership in
any fixed ideal power passes to rapid limits by scalar testing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open TensorProduct Rapid
open scoped TensorProduct

variable {A : Type} [CommRing A] [Algebra ℝ A] {B : Base A}

theorem Base.partial_layer {E : Type} [AddCommGroup E] [Module A E]
    {P Q : ℕ → Module.End A E} (hP : Nested P) (hq : ∀ n, B.Small 1 (Q n-P n))
    (x : E) (n : ℕ) :
    partialSum P Q n x - (x - previous P n x) ∈ B.layer E 1 := by
  induction n with
  | zero => simp [partialSum,previous_zero]
  | succ n ih =>
    rw [partialSum_succ,previous_succ]
    have hh := (B.layer E 1).sub_mem ih (hq n (previous P n x))
    rw [LinearMap.sub_apply,hP.collapse] at hh
    convert hh using 1
    abel

variable {S : Type} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ A]
    {F : Rapid ℝ S} {P Q : ℕ → Module.End A (A ⊗[ℝ] S)}
    {x z : A ⊗[ℝ] S}

theorem Base.limit_layer {u : ℕ → A ⊗[ℝ] S} {k : ℕ}
    (h : (F.tensor A).Tends u x) (hu : ∀ n, u n ∈ B.layer _ k) : x ∈ B.layer _ k := by
  refine mem_of_coefficients fun l hl => ?_
  have hh := (F.tensor_iff A).mp (show (fun n => u n-x) ∈ (F.tensor A).sequences from h) l
  have he (n) : coefficient l (u n) = 0 := coefficient_zero (hu n) hl
  simp only [map_sub,he,zero_sub] at hh
  exact neg_eq_zero.mp (F.separated _ hh)

theorem Base.leading (hP : Nested P) (hq : ∀ n, B.Small 1 (Q n-P n))
    (hx : x ∈ (F.tensor A).kernel P)
    (hz : (F.tensor A).Tends (fun n => partialSum P Q n x) z) :
    z - x ∈ B.layer _ 1 := by
  refine Base.limit_layer (F := F) ?_ (Base.partial_layer hP hq x)
  have he : (fun n => partialSum P Q n x - (x - previous P n x) - (z-x)) =
      (fun n => partialSum P Q n x - z) + (fun n => previous P n x) := by
    funext n
    rw [Pi.add_apply]
    abel
  unfold Tends
  rw [he]
  exact (F.tensor A).sequences.add_mem hz (previous_mem hx)

end UniqueCFT.Report.Null
end
