module

public import NonGaussianQFT.Grid.Basic

/-! Restricting currents to an induced region, with an optional translation.
The independent-spin factor in the expansion cancels exactly against the
multiplicity of configurations on the isolated exterior vertices. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open RandomCurrent FiniteSpin

/-- The ambient bond retains precisely its two original endpoints. -/
theorem mem_edges_inside {D S : Finset Site} {e : ↥(bonds D)} :
    e ∈ (graph D).edges (inside D S) ↔ e.val ∈ bonds S := by
  simp

private def spinWeight (D : Finset Site) (T : Finset ↥D) (σ : ↥D → Bool) : ℝ :=
  boltzmann ((graph D).edges T) (edgeExponents (graph D).left (graph D).right)
    (graph D).coupling σ

private theorem sum_spinWeight (D : Finset Site) (T : Finset ↥D) :
    (∑ σ, spinWeight D T σ) = (2 : ℝ) ^ Fintype.card ↥D * (graph D).Z T 0 := by
  simpa only [spinWeight, numerator, monomial_zero, mul_one, Pi.zero_apply, Nat.cast_zero,
    ← Pi.zero_def] using (graph D).numerator_eq_Z T 0

private theorem corr_eq_spinWeight (D : Finset Site) (T : Finset ↥D) (x y : ↥D) :
    (graph D).corr T x y =
      (∑ σ, spinWeight D T σ * (sign (σ x) * sign (σ y))) / ∑ σ, spinWeight D T σ := by
  rw [Graph.corr_eq_expectation]
  simp only [spinWeight, expectation, numerator, monomial_add, monomial_single, monomial_zero, mul_one]

variable {S D : Finset Site}

/-- Embed a translated copy of the smaller domain into the ambient vertex set. -/
private def shiftSite (z : Site) (h : translate z S ⊆ D) : ↥S ↪ ↥D where
  toFun x := ⟨x.val + z, h (add_mem_translate.mpr x.property)⟩
  inj' _ _ he := Subtype.ext (add_right_cancel (congrArg Subtype.val he))

private def shiftBond (z : Site) : BoxBond ≃ BoxBond :=
  Equiv.prodCongr (Equiv.addRight z) (Equiv.refl (Fin 3))

private theorem shiftBond_source (z : Site) (e : BoxBond) :
    (shiftBond z e).1 = e.1 + z := rfl

private theorem shiftBond_target (z : Site) (e : BoxBond) :
    boxBondTarget (shiftBond z e) = boxBondTarget e + z := by
  change e.1 + z + Pi.single e.2 1 = e.1 + Pi.single e.2 1 + z
  ac_rfl

private theorem shiftBond_mem (z : Site) (e : BoxBond) :
    shiftBond z e ∈ bonds (translate z S) ↔ e ∈ bonds S := by
  rw [mem_bonds, shiftBond_source, shiftBond_target, add_mem_translate, add_mem_translate, mem_bonds]

private def liftBond (z : Site) (h : translate z S ⊆ D) : ↥(bonds S) ↪ ↥(bonds D) where
  toFun e := ⟨shiftBond z e.val, by
    have he := mem_bonds.mp ((shiftBond_mem z _).mpr e.property)
    exact mem_bonds.mpr ⟨h he.1, h he.2⟩⟩
  inj' _ _ he := Subtype.ext ((shiftBond z).injective (congrArg Subtype.val he))

/-- The induced Boltzmann factor reads only spins on the embedded sites. -/
private theorem spinWeight_shift (z : Site) (h : translate z S ⊆ D) (σ : ↥D → Bool) :
    spinWeight D (inside D (translate z S)) σ =
      spinWeight S Finset.univ (σ ∘ shiftSite z h) := by
  simp only [spinWeight, boltzmann, edgeExponents, monomial_add, monomial_single, coupling_eq]
  congr 1
  symm
  refine Finset.sum_bij (fun e _ => liftBond z h e) ?_ ?_ ?_ ?_
  · intro e _
    exact mem_edges_inside.mpr ((shiftBond_mem z _).mpr e.property)
  · exact fun _ _ _ _ he => (liftBond z h).injective he
  · intro e he
    have ha : (shiftBond z).symm e.val ∈ bonds S := by
      rw [← shiftBond_mem z, Equiv.apply_symm_apply]
      exact mem_edges_inside.mp he
    exact ⟨⟨_, ha⟩, by simp, Subtype.ext ((shiftBond z).apply_symm_apply e.val)⟩
  · intro e _
    have hl : (graph D).left (liftBond z h e) = shiftSite z h ((graph S).left e) := rfl
    have hr : (graph D).right (liftBond z h e) = shiftSite z h ((graph S).right e) :=
      Subtype.ext (shiftBond_target z e.val)
    rw [hl, hr]
    rfl

/-- Translating a region into a larger graph and suppressing all other edges
leaves its current partition sum unchanged. -/
theorem Z_inside_translate (z : Site) (h : translate z S ⊆ D) :
    (graph D).Z (inside D (translate z S)) 0 = Z S := by
  obtain ⟨c, _, hsum⟩ := sum_pullbackSpinConfig (shiftSite z h)
  have hc : (2 : ℝ) ^ Fintype.card ↥D = c * (2 : ℝ) ^ Fintype.card ↥S := by
    simpa [Fintype.card_fun] using hsum (fun _ => 1)
  apply mul_left_cancel₀ (show (2 : ℝ) ^ Fintype.card ↥D ≠ 0 by positivity)
  rw [← sum_spinWeight]
  simp_rw [spinWeight_shift z h]
  rw [hsum (spinWeight S Finset.univ), sum_spinWeight, hc, mul_assoc]
  rfl

private theorem corr_inside_shiftSite (z : Site) (h : translate z S ⊆ D) (x y : ↥S) :
    (graph D).corr (inside D (translate z S)) (shiftSite z h x) (shiftSite z h y) =
      (graph S).corr Finset.univ x y := by
  obtain ⟨c, hc, hsum⟩ := sum_pullbackSpinConfig (shiftSite z h)
  rw [corr_eq_spinWeight, corr_eq_spinWeight]
  simp_rw [spinWeight_shift z h]
  let F := fun σ : ↥S → Bool => spinWeight S Finset.univ σ * (sign (σ x) * sign (σ y))
  change (∑ σ : ↥D → Bool, F (σ ∘ shiftSite z h)) /
      (∑ σ : ↥D → Bool, spinWeight S Finset.univ (σ ∘ shiftSite z h)) = _
  rw [hsum F, hsum (spinWeight S Finset.univ), mul_div_mul_left _ _ hc.ne']

/-- Shifted restriction, including the zero extension at deleted endpoints. -/
theorem corrIn_inside_translate (z : Site) (h : translate z S ⊆ D) (x y : ↥D) :
    (graph D).corrIn (inside D (translate z S)) x y = G S (x.val - z) (y.val - z) := by
  simp only [Graph.corrIn, mem_inside, mem_translate]
  by_cases hx : x.val - z ∈ S
  · by_cases hy : y.val - z ∈ S
    · rw [ite_eq_left ⟨hx, hy⟩, G_of_mem hx hy]
      have he (a : ↥D) (ha : a.val - z ∈ S) : shiftSite z h ⟨a.val - z, ha⟩ = a :=
        Subtype.ext (sub_add_cancel _ _)
      simpa only [he x hx, he y hy] using
        corr_inside_shiftSite z h ⟨x.val - z, hx⟩ ⟨y.val - z, hy⟩
    · simp [G, hy]
  · simp [G, hx]

/-- The sourceless current partition sum of an induced subgraph is intrinsic. -/
theorem Z_inside (h : S ⊆ D) : (graph D).Z (inside D S) 0 = Z S := by
  simpa only [translate_zero] using Z_inside_translate 0 (S := S) (D := D) (by simpa using h)

/-- The induced graph gives the intrinsic free correlation of the subdomain. -/
theorem corrIn_inside (h : S ⊆ D) (x y : ↥D) :
    (graph D).corrIn (inside D S) x y = G S x.val y.val := by
  simpa only [translate_zero, sub_zero] using
    corrIn_inside_translate 0 (S := S) (D := D) (by simpa using h) x y

/-- The zero extension of the two-point function increases under domain inclusion. -/
theorem G_mono (h : S ⊆ D) (x y : Site) : G S x y ≤ G D x y := by
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · rw [G_of_mem (h hx) (h hy)]
      exact (corrIn_inside h ⟨x, h hx⟩ ⟨y, h hy⟩).symm.le.trans
        ((graph D).corrIn_le_corr (Finset.subset_univ _) _ _)
    · simpa [G, hy] using G_nonneg D x y
  · simpa [G, hx] using G_nonneg D x y

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
end
