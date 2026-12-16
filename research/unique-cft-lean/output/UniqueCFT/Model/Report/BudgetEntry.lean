module

public import UniqueCFT.Model.Report.Budget
public import UniqueCFT.Model.Report.BudgetBrook
public import UniqueCFT.Lattice.Report.BlockApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniformly accurate approximation to the physical readout using
only finitely many one-site conditional coordinates. The finite buffer
is fixed before taking a segment of arbitrary length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Orbit

open Set Filter QFTModel.Ising3D
open Response.Block (U Table)
open Instrument (entry restrictReading)
open scoped Classical NNReal

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n m : ℕ} (O : Orbit P s n) {r : ℝ}

/-- The normalized cosine depends Lipschitz-continuously on the
probabilities of the actual orbit. Use an extension to evaluate it
on a finite approximation whose variance is not prescribed. -/
theorem signal_extension (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∀ᶠ m : ℕ in atTop, ∀ f : RealTest, ∃ (K : ℝ≥0) (g : (Table m P.menu.A → ℝ) → ℝ),
      LipschitzWith K g ∧ ∀ i, O.signal m f i = g (O.law m i).mass := by
  filter_upwards [O.signal_lipschitz_eventually hr hp] with m hm f
  obtain ⟨K,hK,h⟩ := hm f
  let F := fun q : Table m P.menu.A → ℝ =>
    ∑ x, q x * Real.cos ((Real.sqrt (∑ y, q y * (U m p.test P.menu.mark y)^2))⁻¹ *
      U m f P.menu.mark x)
  have hl : LipschitzOnWith ⟨K,hK⟩ F (range fun i => (O.law m i).mass) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact h i j
  obtain ⟨g,hg,he⟩ := hl.extend_real
  exact ⟨_,g,hg,fun i => he ⟨i,rfl⟩⟩

theorem law_approximation (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (a : Site → P.menu.A) :
    ∃ (S : Finset Site) (u : ℕ → Table m P.menu.A → ℝ),
      (∀ k, dist (O.law m k).mass (u k) ≤ δ) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ i j, dist (u i) (u j) ≤ K *
        dist (entry (O.state i).conditional S a) (entry (O.state j).conditional S a) := by
  obtain ⟨d,_,hd⟩ := exists_shield ν hδ
  let S := buffer d (m+1)
  let f := fun x : Table m P.menu.A => restrictReading (buffer_subset d (Nat.le_succ m))
    (fun y => if y = x then (1 : ℝ) else 0)
  let q := fun i => entry (O.state i).conditional S a
  let u := fun i => Brook.observations (S.restrict a) f (q i)
  obtain ⟨K,hK⟩ := Brook.observations_lipschitz (S.restrict a) f (half_pos P.menu.pos)
  have hq (i) : q i ∈ Icc (fun _ => P.menu.floor / 2) (fun _ => 1) :=
    ⟨fun _ => (O.state i).conditional_lower _ _ _, fun _ => Law.le_one _ _⟩
  refine ⟨S,u,?_,K,K.coe_nonneg,fun i j => hK.dist_le_mul _ (hq i) _ (hq j)⟩
  intro k
  rw [dist_comm]
  apply (dist_pi_le_iff hδ.le).mpr
  intro x
  rw [Real.dist_eq]
  exact (O.state k).central_atom hd hδ x a (S.restrict a)

/-- Fixed finite conditional coordinates suffice for each prescribed
accuracy. The Lipschitz constant may depend on the accuracy. -/
theorem entry_approximation (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∀ᶠ m : ℕ in atTop, ∀ (f : RealTest) (ε : ℝ), 0 < ε → ∀ a : Site → P.menu.A,
      ∃ (S : Finset Site) (z : ℕ → ℝ),
      (∀ k, dist (O.signal m f k) (z k) ≤ ε) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ i j, dist (z i) (z j) ≤ K *
        dist (entry (O.state i).conditional S a) (entry (O.state j).conditional S a) := by
  filter_upwards [O.signal_extension hr hp] with m hm f ε hε a
  obtain ⟨K,g,hg,he⟩ := hm f
  have hk : 0 < (K:ℝ) + 1 := by positivity
  obtain ⟨S,u,hu,L,hL,hl⟩ := O.law_approximation m (div_pos hε hk) a
  refine ⟨S,fun i => g (u i),?_, K * L, mul_nonneg K.coe_nonneg hL, ?_⟩
  · intro k
    rw [he]
    apply (hg.dist_le_mul _ _).trans
    exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) (hu k)
      dist_nonneg hk.le).trans_eq (mul_div_cancel₀ _ hk.ne')
  · intro i j
    rw [mul_assoc]
    exact (hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hl i j) K.coe_nonneg)

end UniqueCFT.Report.Orbit
end
