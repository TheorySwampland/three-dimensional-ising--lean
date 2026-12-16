module

public import UniqueCFT.Entropy.WordMerge
public import UniqueCFT.Entropy.SubmodularInfo
public import Mathlib.Basic.ENNReal.Real

/-!
# Two cuts of one tube

On the two time slices the central tube can be written either as the
first disk with its right arm or as the second disk with its left arm.
The resulting chain identity uses conditional information only. A finite
region implementation uses submodularity for nonnegativity. An extended
nonnegative implementation needs finiteness only for the observed cuts.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord

open scoped ENNReal

/-- The data at a cut. Arguments of `info` are left arm, disk, right arm. -/
structure Cut (A R : Type*) where
  join : A → A → A
  apart : A → A → Prop
  info : A → A → A → R

namespace Cut

variable {A R α : Type*} {C : Cut A R}

/-- A four-part decomposition of one slice. -/
structure Four (C : Cut A R) (l b u r : A) : Prop where
  lb : C.apart l b
  lu : C.apart l u
  lr : C.apart l r
  bu : C.apart b u
  br : C.apart b r
  ur : C.apart u r

/-- Chain and symmetry on the actual separated slices suffice. -/
structure Chain [Add R] (C : Cut A R) : Prop where
  split : ∀ {l b u r}, C.Four l b u r →
    C.info l b (C.join u r) = C.info l b u + C.info l (C.join b u) r
  swap : ∀ {l b u r}, C.Four l b u r →
    C.info l (C.join b u) r = C.info r (C.join b u) l

/-- The two central disks may differ. Their swept middle tubes coincide. -/
structure Pair (C : Cut A R) where
  left : A
  right : A
  disk₁ : A
  disk₂ : A
  arm₁ : A
  arm₂ : A
  first : C.Four left disk₁ arm₁ right
  second : C.Four right disk₂ arm₂ left
  tube : C.join disk₁ arm₁ = C.join disk₂ arm₂

/-- The four observed quantities on the two decompositions. -/
structure Reads (t : C.Pair) (d : List α → List α → R) (p q r : List α) : Prop where
  outer₁ : d p (q ++ r) = C.info t.left t.disk₁ (C.join t.arm₁ t.right)
  inner₁ : d p q = C.info t.left t.disk₁ t.arm₁
  outer₂ : d (p ++ q) r = C.info t.right t.disk₂ (C.join t.arm₂ t.left)
  inner₂ : d q r = C.info t.right t.disk₂ t.arm₂

/-- Realization by the two slices for every three consecutive subpaths. -/
structure Realizes [Zero R] (C : Cut A R) (d : List α → List α → R) : Prop where
  nil_left : ∀ p, d [] p = 0
  nil_right : ∀ p, d p [] = 0
  cuts : ∀ p q r, ∃ t : C.Pair, Reads t d p q r

theorem Reads.chain [AddCommSemigroup R] {t : C.Pair} {d : List α → List α → R}
    {p q r : List α} (h : Reads t d p q r) (hc : C.Chain) :
    d p (q ++ r) + d q r = d p q + d (p ++ q) r := by
  rw [h.outer₁, h.outer₂, h.inner₁, h.inner₂, hc.split t.first, hc.split t.second,
    hc.swap t.first, t.tube]
  ac_rfl

theorem Realizes.mergeLaw {B : Cut A ℝ} {d : List α → List α → ℝ}
    (h : B.Realizes d) (hc : B.Chain)
    (hn : ∀ {l b u : A}, B.apart l b → B.apart l u → B.apart b u → 0 ≤ B.info l b u) :
    MergeLaw d where
  nil_left := h.nil_left
  nil_right := h.nil_right
  nonneg p q := by
    obtain ⟨t, ht⟩ := h.cuts p q []
    rw [ht.inner₁]
    exact hn t.first.lb t.first.lu t.first.bu
  chain p q r := by
    obtain ⟨_, ht⟩ := h.cuts p q r
    exact ht.chain hc

/-- The two-slice identity can be proved before testing finiteness. -/
theorem Realizes.mergeLaw_toReal {B : Cut A ℝ≥0∞} {d : List α → List α → ℝ≥0∞}
    (h : B.Realizes d) (hc : B.Chain) (hf : ∀ p q, d p q ≠ ⊤) :
    MergeLaw (fun p q => (d p q).toReal) where
  nil_left p := by simp [h.nil_left]
  nil_right p := by simp [h.nil_right]
  nonneg _ _ := ENNReal.toReal_nonneg
  chain p q r := by
    obtain ⟨_, ht⟩ := h.cuts p q r
    simpa only [ENNReal.toReal_add (hf _ _) (hf _ _)] using
      congrArg ENNReal.toReal (ht.chain hc)

section Finite

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → ℝ}

/-- For finite spin regions, a slice consists of disjoint site sets. -/
def finite (S : Finset ι → ℝ) : Cut (Finset ι) ℝ :=
  ⟨(· ∪ ·), Disjoint, cmi S⟩

theorem finite_chain (S : Finset ι → ℝ) : (finite S).Chain where
  split _ := cmi_chain S _ _ _ _
  swap _ := cmi_symm S _ _ _

/-- Strong subadditivity supplies all signs in the finite case. -/
theorem Realizes.finite_mergeLaw {d : List α → List α → ℝ}
    (h : (finite S).Realizes d) (hs : Submodular S) : MergeLaw d :=
  h.mergeLaw (finite_chain S) (fun _ hlr _ => hs.cmi_nonneg_of_disjoint hlr)

end Finite
end Cut
end UniqueCFT.Entropy.PulseWord
end
