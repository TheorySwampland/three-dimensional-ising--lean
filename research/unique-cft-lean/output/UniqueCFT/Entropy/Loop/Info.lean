module

public import UniqueCFT.Geometry.LoopEntropy
public import UniqueCFT.Entropy.SubmodularInfo

/-! Upper control of J* by two mutual informations. All other terms
are subtractions of nonnegative conditional mutual informations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Set

variable {X : Type*}

namespace LoopEntropy

/-- Only these two separated mutual informations need upper bounds. -/
def separated (q : LoopEntropy X) : ℝ :=
  mutualInfo q.S q.U q.V + mutualInfo q.S q.inside q.outside

/-- Conditional information at the annular gap and at each of the
eight mixed angular differences. -/
structure Positive (q : LoopEntropy X) : Prop where
  gap : 0 ≤ conditional q.S (q.U ∪ q.V) q.gap₁ q.gap₂
  step : ∀ j ∈ Finset.Ico (4 : ℕ) 12, 0 ≤ (q.piece j).info q.S

theorem observable_le {q : LoopEntropy X} (h : q.Positive) :
    q.observable ≤ q.separated := by
  have hs : 0 ≤ ∑ j ∈ Finset.Ico (4 : ℕ) 12, (12 - (j : ℝ)) * (q.piece j).info q.S := by
    refine Finset.sum_nonneg fun j hj => mul_nonneg (sub_nonneg.mpr ?_) (h.step j hj)
    exact_mod_cast (Finset.mem_Ico.mp hj).2.le
  exact (sub_le_self _ (mul_nonneg two_pos.le hs)).trans (sub_le_self _ h.gap)

end LoopEntropy

/-- Evaluate a finite-region entropy on finite sets, and read cofinite
sets through their finite complement. The unused case of two infinite
sides has value zero. No infinite-region entropy is required. -/
def fromFinite (S : Finset X → ℝ) (A : Set X) : ℝ := by
  classical
  exact if h : A.Finite then S h.toFinset else if h : Aᶜ.Finite then S h.toFinset else 0

namespace fromFinite

variable {S : Finset X → ℝ} {A H U V : Set X}

theorem finite (h : A.Finite) : fromFinite S A = S h.toFinset := by
  simp only [fromFinite, dite_eq_left h]

theorem pure [Infinite X] (S : Finset X → ℝ) (A : Set X) :
    fromFinite S Aᶜ = fromFinite S A := by
  by_cases h : A.Finite
  · simp [fromFinite, h, h.infinite_compl]
  · simp [fromFinite, h]

theorem union [DecidableEq X] (ha : A.Finite) (hb : H.Finite) :
    fromFinite S (A ∪ H) = S (ha.toFinset ∪ hb.toFinset) := by
  rw [finite (ha.union hb)]
  congr 1
  ext x
  simp

/-- On three finite regions the conditional expression is precisely
the finite-lattice CMI used in strong subadditivity. -/
theorem info [DecidableEq X] (h : H.Finite) (hu : U.Finite) (hv : V.Finite) :
    conditional (fromFinite S) H U V = Entropy.cmi S hu.toFinset h.toFinset hv.toFinset := by
  unfold conditional Entropy.cmi
  rw [union h hu, union h hv, finite h, union (h.union hu) hv]
  have he : (h.union hu).toFinset = hu.toFinset ∪ h.toFinset := by ext x; simp [or_comm]
  rw [he, Finset.union_comm h.toFinset]

theorem nonneg [DecidableEq X] (hs : Entropy.Submodular S)
    (h : H.Finite) (hu : U.Finite) (hv : V.Finite) (hd : U ∩ V ⊆ H) :
    0 ≤ conditional (fromFinite S) H U V := by
  rw [info h hu hv]
  apply hs.cmi_nonneg
  intro x hx
  simp only [Finite.mem_toFinset, Finset.mem_inter] at hx ⊢
  exact hd hx

end fromFinite
end UniqueCFT.Geometry
end
