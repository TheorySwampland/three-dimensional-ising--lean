module

public import Mathlib.Analysis.InnerProductSpace.StandardSubspace
import Mathlib.Tactic.Module

/-! The Tomita graph of a standard real subspace. The graph presentation
records the domain of this generally unbounded conjugate-linear involution
without assigning arbitrary values off its domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex ClosedSubmodule
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem mulI_mem {K : ClosedSubmodule ℝ E} {x : E} (hx : x ∈ K) :
    I • x ∈ K.mulI := by
  rw [mulI, mem_mapEquiv_iff, scalarSMulCLE_symm_apply]
  simpa only [Units.smul_def, Units.val_inv_eq_inv_val, val_UnitI, inv_I, ← mul_smul,
    neg_mul, I_mul_I, neg_neg, one_smul] using! hx

theorem mem_mulI_iff {K : ClosedSubmodule ℝ E} {x : E} :
    x ∈ K.mulI ↔ ∃ y ∈ K, x = I • y := by
  constructor
  · intro hx
    rw [mulI, mem_mapEquiv_iff] at hx
    exact ⟨_, hx, ((scalarSMulCLE E UnitI).apply_symm_apply x).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact mulI_mem hy

/-- The Tomita graph for S sends a + i b to a - i b for a,b in S. -/
def Graph (S : StandardSubspace E) (x y : E) : Prop :=
  x + y ∈ S.toClosedSubmodule ∧ x - y ∈ S.toClosedSubmodule.mulI

namespace Graph

variable {S : StandardSubspace E} {x y u v : E}

theorem fixed (hx : x ∈ S.toClosedSubmodule) : Graph S x x :=
  ⟨S.toClosedSubmodule.add_mem hx hx, by rw [sub_self]; exact zero_mem _⟩

theorem negated (hx : x ∈ S.toClosedSubmodule.mulI) : Graph S x (-x) := by
  exact ⟨by rw [add_neg_cancel]; exact zero_mem _,
    by rw [sub_neg_eq_add]; exact S.toClosedSubmodule.mulI.add_mem hx hx⟩

theorem add (h : Graph S x y) (k : Graph S u v) : Graph S (x + u) (y + v) := by
  exact ⟨by rw [add_add_add_comm]; exact S.toClosedSubmodule.add_mem h.1 k.1,
    by rw [add_sub_add_comm]; exact S.toClosedSubmodule.mulI.add_mem h.2 k.2⟩

theorem sub (h : Graph S x y) (k : Graph S u v) : Graph S (x - u) (y - v) := by
  exact ⟨by rw [sub_add_sub_comm]; exact S.toClosedSubmodule.sub_mem h.1 k.1,
    by rw [sub_sub_sub_comm]; exact S.toClosedSubmodule.mulI.sub_mem h.2 k.2⟩

theorem real_smul (h : Graph S x y) (r : ℝ) : Graph S (r • x) (r • y) := by
  exact ⟨by rw [← smul_add]; exact S.toClosedSubmodule.smul_mem r h.1,
    by rw [← smul_sub]; exact S.toClosedSubmodule.mulI.smul_mem r h.2⟩

theorem mul_I (h : Graph S x y) : Graph S (I • x) (-I • y) := by
  have hh := mulI_mem h.2
  rw [mulI_mulI_eq] at hh
  exact ⟨by rw [neg_smul, ← sub_eq_add_neg, ← smul_sub]; exact hh,
    by rw [neg_smul, sub_neg_eq_add, ← smul_add]; exact mulI_mem h.1⟩

/-- Conjugate linearity holds with the exact graph domain. -/
theorem smul (h : Graph S x y) (z : ℂ) : Graph S (z • x) (conj z • y) := by
  have hh := (h.real_smul z.re).add (h.mul_I.real_smul z.im)
  rw [← coe_smul, ← coe_smul, ← coe_smul, ← coe_smul, ← mul_smul, ← mul_smul,
    ← add_smul, ← add_smul, Complex.re_add_im] at hh
  rwa [show (z.re : ℂ) + z.im * -I = conj z by apply Complex.ext <;> simp] at hh

theorem swap (h : Graph S x y) : Graph S y x := by
  exact ⟨by rw [add_comm]; exact h.1,
    by rw [← neg_sub]; exact S.toClosedSubmodule.mulI.neg_mem h.2⟩

theorem zero_left (h : Graph S 0 y) : y = 0 := by
  have hy : y ∈ S.toClosedSubmodule ⊓ S.toClosedSubmodule.mulI := by
    exact ⟨by simpa only [zero_add] using! h.1,
      by simpa only [zero_sub, neg_neg] using! S.toClosedSubmodule.mulI.neg_mem h.2⟩
  rwa [S.IsSeparating, mem_bot] at hy

theorem unique (h : Graph S x y) (k : Graph S x v) : y = v := by
  have he := h.sub k
  rw [sub_self] at he
  exact sub_eq_zero.mp he.zero_left

/-- The closed graph follows from closedness of its two real summands. -/
theorem closed (S : StandardSubspace E) : IsClosed {w : E × E | Graph S w.1 w.2} :=
  (S.toClosedSubmodule.isClosed.preimage (continuous_fst.add continuous_snd)).inter
    (S.toClosedSubmodule.mulI.isClosed.preimage (continuous_fst.sub continuous_snd))

/-- The natural complex domain of the involution. -/
def domain (S : StandardSubspace E) : Submodule ℂ E where
  carrier := {x | ∃ y, Graph S x y}
  zero_mem' := ⟨0, fixed (zero_mem _)⟩
  add_mem' := by rintro _ _ ⟨y, hy⟩ ⟨v, hv⟩; exact ⟨_, hy.add hv⟩
  smul_mem' := by rintro z _ ⟨y, hy⟩; exact ⟨_, hy.smul z⟩

/-- Cyclicity is used only to obtain density of the domain. -/
theorem dense (S : StandardSubspace E) : Dense (domain S : Set E) := by
  let T : ClosedSubmodule ℝ E :=
    ⟨((domain S).restrictScalars ℝ).topologicalClosure, isClosed_closure⟩
  have h : S.toClosedSubmodule ⊔ S.toClosedSubmodule.mulI ≤ T := by
    apply sup_le
    · intro x hx
      exact subset_closure (show x ∈ (domain S : Set E) from ⟨_, fixed hx⟩)
    · intro x hx
      exact subset_closure (show x ∈ (domain S : Set E) from ⟨_, negated hx⟩)
  rw [S.IsCyclic] at h
  exact fun x => h (show x ∈ (⊤ : ClosedSubmodule ℝ E) from trivial)

end Graph
end UniqueCFT.Modular
end
