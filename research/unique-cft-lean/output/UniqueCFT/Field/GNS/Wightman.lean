module

public import UniqueCFT.Field.GNS.Field
public import UniqueCFT.Field.GNS.Tensor

/-! The actual Wightman family supplies the positive word functional.
Finite word combinations are grouped by their lengths in a single
Borchers sequence. The resulting Hilbert space, dense domain and
vacuum are canonical for this collection of distributions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped InnerProductSpace ComplexConjugate

variable {d n : ℕ} [NeZero d] (R : WightmanFamily d)

private theorem represent_sum (s : Finset (List (Letter d))) (c : List (Letter d) → ℂ) :
    ∃ a : BorchersSequence d,
      (∀ b, WightmanInnerProduct d R.W a b =
        ∑ u ∈ s, conj (c u) * WightmanInnerProduct d R.W (borchers u) b) ∧
      (∀ b, WightmanInnerProduct d R.W b a =
        ∑ u ∈ s, c u * WightmanInnerProduct d R.W b (borchers u)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, ?_⟩ <;> intro b <;>
      simp [WightmanInnerProduct, SchwartzMap.conjTensorProduct_zero_left,
        SchwartzMap.conjTensorProduct_zero_right, (R.axioms.linear _).map_zero]
  | @insert u s hu ih =>
    obtain ⟨a, hl, hr⟩ := ih
    refine ⟨c u • borchers u + a, fun b => ?_, fun b => ?_⟩
    · rw [WightmanInnerProduct_add_left d _ R.axioms.linear,
        WightmanInnerProduct_smul_left d _ R.axioms.linear, hl, Finset.sum_insert hu]
    · rw [WightmanInnerProduct_add_right d _ R.axioms.linear,
        WightmanInnerProduct_smul_right d _ R.axioms.linear, hr, Finset.sum_insert hu]

/-- Positivity on the entire free word algebra, including combinations
of arbitrary different particle numbers and the empty word. -/
theorem positive (f : List (Letter d) →₀ ℂ) : 0 ≤ (form (moment R.W) f f).re := by
  classical
  obtain ⟨a, hl, hr⟩ := represent_sum R f.support f
  have he : WightmanInnerProduct d R.W a a = form (moment R.W) f f := by
    rw [hl]
    unfold form Finsupp.sum
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [borchers_inner, ← mul_assoc]
  rw [← he]
  exact R.axioms.positive ⟨a.funcs, a.bound, a.bound_spec⟩
    (fun n m => (a.funcs n).conjTensorProduct (a.funcs m)) (fun _ _ _ => rfl)

/-- Word moments of this Wightman family. -/
def family : Family (Letter d) := ⟨moment R.W, hermitian R, positive R⟩

/-- The Hilbert space reconstructed from words of real Schwartz tests. -/
abbrev space := (family R).Space

/-- The dense polynomial domain of the actual field. -/
abbrev domain : Submodule ℂ (space R) := (family R).domain

/-- The vector of a word, with its first letter acting last. -/
def vector (u : List (Letter d)) : space R := (family R).vector u

/-- The empty word. -/
def vacuum : space R := vector R []

/-- Each Hermitian test field preserves the dense polynomial domain. -/
abbrev field (f : Letter d) : Module.End ℂ (domain R) := (family R).field f

theorem dense_domain : Dense (domain R : Set (space R)) := (family R).dense_domain

theorem vector_mem (u : List (Letter d)) : vector R u ∈ domain R := (family R).vector_mem u

theorem inner_vector (u v : List (Letter d)) :
    ⟪vector R u, vector R v⟫_ℂ = moment R.W (u.reverse ++ v) :=
  (family R).inner_vector u v

theorem vacuum_moment (f : Fin n → Letter d) (h : Test d n)
    (hh : ∀ x, h x = ∏ i, (f i (x i) : ℂ)) :
    ⟪vacuum R, vector R (List.ofFn f)⟫_ℂ = R.W n h :=
  (inner_vector R [] _).trans (moment_ofFn R.W f h hh)

theorem vacuum_normalized : ⟪vacuum R, vacuum R⟫_ℂ = 1 := by
  rw [vacuum, inner_vector]
  change R.W 0 (tensor ([] : List (Letter d))) = 1
  rw [R.axioms.normalized, tensor_apply]
  simp

theorem field_vector (f : Letter d) (u : List (Letter d)) :
    (field R f ⟨vector R u, vector_mem R u⟩).val = vector R (f :: u) :=
  (family R).field_vector f u

theorem field_symmetric (f : Letter d) (x y : domain R) :
    ⟪(field R f x).val, y.val⟫_ℂ = ⟪x.val, (field R f y).val⟫_ℂ :=
  (family R).field_symmetric f x y

end UniqueCFT.GNS
end
