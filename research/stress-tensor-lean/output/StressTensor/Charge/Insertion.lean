module

public import StressTensor.Charge.Response
import StressTensor.Sampling

/-! The non-scalar part of the dilation test pairs with the separated
three-point function, including at finite positive scales. -/

@[expose] public section
noncomputable section
namespace StressTensor.Charge

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {Δ c t : ℝ} {χ : ℝ → ℝ} {f F : Point 2 → ℝ} {T : StressInsertion}

theorem Window.test_separation (w : Window Δ χ f F) (ht : 0 < t) (hd : Separated χ f F t)
    {a b : RealTest} (ha : ∀ x, a (t ^ 2 • x) = f x)
    (hb : ∀ y, b (e + t ^ 2 • y) = f y)
    {H : Point 2 → Tensor} (hH : ∀ u, H (t • u) = shell χ u)
    (z : Point 2) (hz : z ∈ tsupport H) (q : Config 2 2)
    (hq : ∀ i, q i ∈ tsupport (![a,b] i : Point 2 → ℝ)) : IsSeparated ![z] q := by
  obtain ⟨u, hu, rfl⟩ := (dilated_support ht hH w.shell_compact).2 hz
  obtain ⟨x, hx, he⟩ := (dilated_support (sq_pos_of_pos ht) ha w.compact).2 (hq 0)
  obtain ⟨y, hy, he'⟩ := (outer_support (sq_pos_of_pos ht) hb w.compact).2 (hq 1)
  have hq' : q = ![t ^ 2 • x, e + t ^ 2 • y] := by
    funext i
    fin_cases i
    · exact he.symm
    · exact he'.symm
  rw [hq']
  exact separated_triple (hd.near _ hu _ hx) (hd.far _ hu _ hy)
    (hd.pair x (Or.inl hx) y hy)

theorem insertion_point (ht : 0 < t) (hd : Separated χ f F t)
    (h3 : ThreePoint.HasThreePoint Δ T.kernel c)
    {a b : RealTest} (ha : ∀ x, a (t ^ 2 • x) = f x)
    (hb : ∀ y, b (e + t ^ 2 • y) = f y)
    {H : Point 2 → Tensor} (hH : ∀ u, H (t • u) = shell χ u)
    (u : Point 2) (q : Pair) :
    insertion Δ c χ f t (u,q) =
      t ^ 3 * (T.kernel 1 2 ![t • u] (probes t q) ![H (t • u)] *
        ∏ i, ![a,b] i (probes t q i)) := by
  simp only [insertion, probes, profile, ite_eq_left ht, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, ha, hb, hH]
  by_cases hx : f q.1 = 0
  · simp [hx]
  by_cases hy : f q.2 = 0
  · simp [hy]
  by_cases h : shell χ u = 0
  · have hzero (y : Config 2 2) : T.kernel 1 2 ![t • u] y ![shell χ u] = 0 :=
      (T.kernel 1 2 ![t • u] y).map_coord_zero 0 h
    rw [hzero]
    simp [h, contract]
  have hu := subset_tsupport _ h
  have h₁ := subset_tsupport _ hx
  have h₂ := subset_tsupport _ hy
  rw [h3 _ _ _ (hd.near _ hu _ h₁) (hd.far _ hu _ h₂) (hd.pair _ (Or.inl h₁) _ h₂)]
  ring

theorem Window.insertion_eq (w : Window Δ χ f F) (ht : 0 < t) (hd : Separated χ f F t)
    (hi : Integrable (insertion Δ c χ f t) volume) (hA : AgreesAtSeparation T)
    (h3 : ThreePoint.HasThreePoint Δ T.kernel c)
    {a b : RealTest} (ha : ∀ x, a (t ^ 2 • x) = f x)
    (hb : ∀ y, b (e + t ^ 2 • y) = f y)
    {H : Point 2 → Tensor} (hs : IsTensorTest H)
    (hH : ∀ u, H (t • u) = shell χ u) :
    (∫ p, insertion Δ c χ f t p) = jac t * T.smeared 2 H ![a,b] := by
  have hab := compact_pair (dilated_support (sq_pos_of_pos ht) ha w.compact).1
    (outer_support (sq_pos_of_pos ht) hb w.compact).1
  obtain ⟨hI, he⟩ := hA 2 ![a,b] hab H hs (w.test_separation ht hd ha hb hH)
  rw [he]
  exact triple_integral hI ht hi (insertion_point ht hd h3 ha hb hH)

end StressTensor.Charge
end
