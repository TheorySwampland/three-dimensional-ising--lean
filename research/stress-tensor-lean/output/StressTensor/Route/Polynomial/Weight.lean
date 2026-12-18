module

public import StressTensor.Route.Polynomial.Alphabet
public import StressTensor.Route.Positive
public import StressTensor.Route.Geometry.Basic

/-! Factor the original Gibbs weight into positive polynomials in the folded
coordinates. The local degree counts only the bonds incident on one orbit,
including their multiplicities. A selected bond can be absorbed at the same
local cost. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (boxBonds)

namespace Polynomial

structure Expansion (β d : ℝ) (m : ℕ) : Prop where
  bounded : ∀ {f : Fold} {R : ℕ}, Edges f R → ∀ x : Site,
    Positive f R x m (fun σ => weight β .free σ)
  absorb : ∀ {f : Fold} {R : ℕ}, Edges f R → ∀ {x : Site} (i : Fin 3),
    Valid f R x → Valid f R (x + Pi.single i 1) → ∀ c : Color,
    Good f R (fun σ => weight β .free σ *
      (1 - d * (Y f R x c σ * Y f R (x + Pi.single i 1) c σ)))

variable {f : Fold} {R : ℕ} {β d : ℝ} {n : ℕ}

private abbrev Label := (Site × Fin 3) × Color

private def labels (R : ℕ) : Finset Label := boxBonds R ×ˢ Finset.univ

private def entry (E : Edges f R) (e : Label) (σ : BoxConfig R) : ℝ :=
  Y f R (E.u e.1) e.2 σ * Y f R (E.v e.1) e.2 σ

private def cost (E : Edges f R) (x : Site) (e : Label) : ℕ :=
  if E.u e.1 = x ∨ E.v e.1 = x then 2 else 0

private theorem entry_positive (E : Edges f R) (x : Site) (e : Label) (he : e ∈ labels R) :
    Positive f R x (cost E x e) (entry E e) := by
  have h := (Finset.mem_product.mp he).1
  have hl := Positive.atom (x := x) (E.left _ h) e.2 le_rfl
  have hr := Positive.atom (x := x) (E.right _ h) e.2 le_rfl
  apply (hl.mul hr).mono
  by_cases hu : E.u e.1 = x <;> by_cases hv : E.v e.1 = x <;> simp [cost, hu, hv]

private theorem degree_sum (E : Edges f R) (n : ℕ) (x : Site) :
    (∑ e ∈ labels R, n * cost E x e) ≤ 24 * (4 * (n * 2)) := by
  rw [labels, Finset.sum_product]
  calc
    _ = ∑ b ∈ boxBonds R, if E.u b = x ∨ E.v b = x then 4 * (n * 2) else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : E.u b = x ∨ E.v b = x <;> simp [cost, Color, h]
    _ ≤ _ := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (E.degree x)

private theorem value_positive (E : Edges f R) (x : Site) {e : Label} (he : e ∈ labels R)
    {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) {v : ℝ → ℝ}
    (hv : ∀ t ∈ bondAlphabet, v t = ∑ i ∈ Finset.range n, p i * t ^ i) :
    Positive f R x (n * cost E x e) (fun σ => v (entry E e σ)) := by
  have heq : (fun σ => v (entry E e σ)) = fun σ =>
      ∑ i ∈ Finset.range n, p i * entry E e σ ^ i :=
    funext fun σ => hv _ (Y_mul_Y_mem _ _ _ _ _ _ σ)
  rw [heq]
  apply Positive.sum (Finset.range n) (A := fun i σ => p i * entry E e σ ^ i)
  exact fun i hi => (((entry_positive E x e he).pow i).mono
    (Nat.mul_le_mul_right _ (Finset.mem_range.mp hi).le)).smul (hp i)

private theorem factor (E : Edges f R) (β : ℝ) (σ : BoxConfig R) :
    weight β .free σ = ∏ e ∈ labels R, Real.exp (β * entry E e σ) := by
  rw [E.weight_eq, labels, Finset.prod_product]
  simp only [entry, Real.exp_sum]

private theorem bounded_weight (E : Edges f R) (x : Site)
    {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hv : ∀ t ∈ bondAlphabet, Real.exp (β * t) = ∑ i ∈ Finset.range n, p i * t ^ i) :
    Positive f R x (24 * (4 * (n * 2))) (fun σ => weight β .free σ) := by
  simp only [factor E β]
  apply Positive.mono _ (degree_sum E n x)
  exact Positive.prod (labels R) (A := fun e σ => Real.exp (β * entry E e σ))
    (d := fun e => n * cost E x e)
    (fun _ he => value_positive E x he hp (v := fun t => Real.exp (β * t)) hv)

private theorem absorb_label (E : Edges f R) (e : Label) (he : e ∈ labels R)
    {p q : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hv : ∀ t ∈ bondAlphabet, Real.exp (β * t) = ∑ i ∈ Finset.range n, p i * t ^ i)
    (hw : ∀ t ∈ bondAlphabet, Real.exp (β * t) * (1 - d * t) =
      ∑ i ∈ Finset.range n, q i * t ^ i) :
    Good f R (fun σ => weight β .free σ * (1 - d * entry E e σ)) := by
  have hrest := Positive.prod ((labels R).erase e)
    (A := fun j σ => Real.exp (β * entry E j σ)) (d := fun j => n * cost E 0 j)
    (fun _ hj => value_positive E 0 (Finset.mem_of_mem_erase hj) hp
      (v := fun t => Real.exp (β * t)) hv)
  have ha := value_positive E 0 he hq (v := fun t => Real.exp (β * t) * (1 - d * t)) hw
  have h := (hrest.mul ha).good
  simp only [← mul_assoc, Finset.prod_erase_mul _ _ he, ← factor E β] at h
  exact h

/-- The same constants apply to all boxes and folded graphs. -/
theorem expansion {β : ℝ} (hb : 0 < β) :
    ∃ (d : ℝ) (m : ℕ), 0 < d ∧ d < 1 ∧ Expansion β d m := by
  obtain ⟨d, n, p, q, hd, hd', hp, hq, h⟩ := exists_poly bondAlphabet hb
  refine ⟨d, 24 * (4 * (n * 2)), hd, hd', ⟨?_, ?_⟩⟩
  · intro f R E x
    exact bounded_weight E x hp (fun t ht => (h t ht).1)
  · intro f R E x i hx hy c
    obtain ⟨he, hu, hv⟩ := E.adjacent i hx hy
    have hlabel : ((x, i), c) ∈ labels R := Finset.mem_product.mpr ⟨he, Finset.mem_univ c⟩
    simpa only [entry, hu, hv] using
      absorb_label E _ hlabel hp hq (fun t ht => (h t ht).1) (fun t ht => (h t ht).2)

end Polynomial

theorem weight_good {f : Fold} {R : ℕ} {β : ℝ} (E : Edges f R) (hb : 0 < β) :
    Good f R (fun σ => weight β .free σ) := by
  obtain ⟨_, _, _, _, h⟩ := Polynomial.expansion hb
  exact (h.bounded E 0).good

end StressTensor.Route
end
