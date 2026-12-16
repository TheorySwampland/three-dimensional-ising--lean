module

public import UniqueCFT.Lattice.Report.Collar.Advance
import IsingI.Harnack.Cut

/-! A translated face advances the rectangular record exactly near the
new strip. For an exterior record, the same statement uses the opposite
translation. A finite outer cutoff is sufficient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open IsingI.Harnack (radius_triangle coord_bound)

variable {I J W : Finset Site} {d : Site} {R h : ℕ}

/-- Agreement with the shifted old box is only required near the added layer. -/
structure Face (I J : Finset Site) (d : Site) (R : ℕ) : Prop where
  sub : I ⊆ J
  shift : ∀ x, ∀ y ∈ J \ I, latticeRadius (x - y) ≤ 4 * R → (x - d ∈ I ↔ x ∈ J)

lemma Face.inside (hf : Face I J d R) : Advances I (J \ I) d R := by
  intro x y hy hx
  rw [hf.shift x y hy (by omega), Finset.mem_sdiff]
  exact ⟨fun h' => or_iff_not_imp_left.mpr fun hn => ⟨h', hn⟩,
    fun h' => h'.elim (fun hi => hf.sub hi) And.left⟩

lemma Face.outside (hf : Face I J d R) (hd : latticeRadius d ≤ R)
    (hw : ∀ y ∈ J, ∀ z, latticeRadius (z - y) ≤ 4 * R → z ∈ W) :
    Advances (W \ J) (J \ I) (-d) R := by
  intro x y hy hx
  have hy' := (Finset.mem_sdiff.mp hy).1
  have hx' : latticeRadius (x + d - y) ≤ 4 * R := by
    have ht := radius_triangle (x + d) x y
    rw [add_sub_cancel_left] at ht
    omega
  have hwx := hw y hy' x (by omega)
  have hwx' := hw y hy' (x+d) hx'
  have hv := hf.shift (x+d) y hy hx'
  rw [add_sub_cancel_right] at hv
  have hs : x ∈ I → x ∈ J := fun h => hf.sub h
  simp only [sub_neg_eq_add, Finset.mem_sdiff, hwx, hwx', true_and, ← hv]
  tauto

/-- A directed step of h sites on a coordinate axis. -/
def step (i : Fin 3) (h : ℕ) : Site := fun j => if j = i then (h : ℤ) else 0

lemma step_radius (i : Fin 3) (h : ℕ) : latticeRadius (step i h) ≤ h := by
  apply Finset.sup_le
  intro j _
  simp only [step]
  split <;> simp

lemma neg_radius (d : Site) : latticeRadius (-d) = latticeRadius d := by
  simp only [latticeRadius, Pi.neg_apply, Int.natAbs_neg]

/-- Lattice box with independent left and right endpoints. -/
def rect (a b : Site) : Finset Site :=
  Fintype.piFinset fun i => Finset.Icc (a i) (b i)

lemma mem_rect {a b x : Site} :
    x ∈ rect a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := by
  simp only [rect, Fintype.mem_piFinset, Finset.mem_Icc]

lemma face_right (a b : Site) (i : Fin 3)
    (hs : h ≤ R) (hw : a i + 5 * (R : ℤ) ≤ b i) :
    Face (rect a b) (rect a (b + step i h)) (step i h) R where
  sub := by
    intro x hx
    apply mem_rect.mpr
    intro j
    obtain ⟨hj, hj'⟩ := mem_rect.mp hx j
    simp only [Pi.add_apply, step]
    split <;> omega
  shift := by
    intro x y hy hd
    obtain ⟨hy, hn⟩ := Finset.mem_sdiff.mp hy
    have hiy : b i < y i := by
      by_contra! hi
      apply hn
      apply mem_rect.mpr
      intro j
      obtain ⟨ha, hb⟩ := mem_rect.mp hy j
      by_cases he : j = i
      · subst j
        exact ⟨ha, hi⟩
      simpa only [Pi.add_apply, step, ite_eq_right he, add_zero] using And.intro ha hb
    have hi := (coord_bound (x-y) i).trans hd
    rw [Pi.sub_apply] at hi
    rw [mem_rect, mem_rect]
    apply forall_congr'
    intro j
    by_cases he : j = i
    · subst j
      simp only [Pi.sub_apply, Pi.add_apply, step, ite_true]
      omega
    simp only [Pi.sub_apply, Pi.add_apply, step, ite_eq_right he, add_zero, sub_zero]

lemma face_left (a b : Site) (i : Fin 3)
    (hs : h ≤ R) (hw : a i + 5 * (R : ℤ) ≤ b i) :
    Face (rect a b) (rect (a - step i h) b) (-step i h) R where
  sub := by
    intro x hx
    apply mem_rect.mpr
    intro j
    obtain ⟨hj, hj'⟩ := mem_rect.mp hx j
    simp only [Pi.sub_apply, step]
    split <;> omega
  shift := by
    intro x y hy hd
    obtain ⟨hy, hn⟩ := Finset.mem_sdiff.mp hy
    have hiy : y i < a i := by
      by_contra! hi
      apply hn
      apply mem_rect.mpr
      intro j
      obtain ⟨ha, hb⟩ := mem_rect.mp hy j
      by_cases he : j = i
      · subst j
        exact ⟨hi, hb⟩
      simpa only [Pi.sub_apply, step, ite_eq_right he, sub_zero] using And.intro ha hb
    have hi := (coord_bound (x-y) i).trans hd
    rw [Pi.sub_apply] at hi
    rw [mem_rect, mem_rect, sub_neg_eq_add]
    apply forall_congr'
    intro j
    by_cases he : j = i
    · subst j
      simp only [Pi.sub_apply, Pi.add_apply, step, ite_true]
      omega
    simp only [Pi.sub_apply, Pi.add_apply, step, ite_eq_right he, add_zero, sub_zero]

end UniqueCFT.Report.Collar
end
