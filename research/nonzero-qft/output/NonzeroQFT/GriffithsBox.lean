module

public import NonzeroQFT.FreeState
public import NonzeroQFT.Griffiths
public import NonzeroQFT.GriffithsRestriction

/-! Identification of the comparator's free-box Gibbs weights with finite ferromagnetic
interactions and monotonicity for nested boxes. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators

/-- An oriented cubic-lattice bond specified by its lower endpoint and direction. -/
abbrev BoxBond := Site × Fin 3

/-- The upper endpoint of a positively oriented bond. -/
def boxBondTarget (b : BoxBond) : Site := b.1 + Pi.single b.2 1

/-- All nearest-neighbor bonds internal to a box, each counted once. -/
def boxBonds (r : ℕ) : Finset BoxBond :=
  ((box r) ×ˢ (Finset.univ : Finset (Fin 3))).filter (fun b => boxBondTarget b ∈ box r)

theorem mem_boxBonds {r : ℕ} {b : BoxBond} :
    b ∈ boxBonds r ↔ b.1 ∈ box r ∧ boxBondTarget b ∈ box r := by
  simp [boxBonds]

private theorem box_subset_of_le {r R : ℕ} (h : r ≤ R) : box r ⊆ box R := by
  intro x hx
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  have hcast : (r : ℤ) ≤ (R : ℤ) := by exact_mod_cast h
  exact fun i => ⟨(neg_le_neg hcast).trans (hx i).1, (hx i).2.trans hcast⟩

/-- The exponent-one monomial on a finite set of sites. -/
def siteExponents (r : ℕ) (sites : Finset Site) : ↥(box r) → ℕ :=
  fun x => if x.val ∈ sites then 1 else 0

private theorem monomial_siteExponents {r : ℕ} {sites : Finset Site}
    (hs : sites ⊆ box r) (σ : BoxConfig r) :
    FiniteSpin.monomial (siteExponents r sites) σ = ∏ x ∈ sites, localSpin .free σ x := by
  calc
    _ = ∏ x : ↥(box r), if x.val ∈ sites then localSpin .free σ x else 1 := by
      unfold FiniteSpin.monomial
      apply Finset.prod_congr rfl
      intro x _
      by_cases hx : x.val ∈ sites <;>
        simp [siteExponents, hx, localSpin, x.property, FiniteSpin.sign]
    _ = ∏ x ∈ sites, localSpin .free σ x := by
      rw [Finset.prod_coe_sort (box r) (fun x : Site =>
        if x ∈ sites then localSpin .free σ x else 1),
        Finset.prod_ite_mem, Finset.inter_eq_right.mpr hs]

/-- The monomial exponents for the two endpoint spins of a bond. -/
def bondExponents (r : ℕ) (b : BoxBond) : ↥(box r) → ℕ :=
  siteExponents r {b.1} + siteExponents r {boxBondTarget b}

theorem bondExponents_eq_pair {r : ℕ} {b : BoxBond} (hb : b ∈ boxBonds r) :
    bondExponents r b =
      Pi.single (⟨b.1, (mem_boxBonds.mp hb).1⟩ : ↥(box r)) 1 +
        Pi.single (⟨boxBondTarget b, (mem_boxBonds.mp hb).2⟩ : ↥(box r)) 1 := by
  funext x
  simp [bondExponents, siteExponents, Pi.single_apply, Subtype.ext_iff]

private theorem monomial_bondExponents {r : ℕ} {b : BoxBond} (hb : b ∈ boxBonds r)
    (σ : BoxConfig r) : FiniteSpin.monomial (bondExponents r b) σ =
      localSpin .free σ b.1 * localSpin .free σ (boxBondTarget b) := by
  obtain ⟨hx, hy⟩ := mem_boxBonds.mp hb
  rw [bondExponents, FiniteSpin.monomial_add,
    monomial_siteExponents (Finset.singleton_subset_iff.mpr hx),
    monomial_siteExponents (Finset.singleton_subset_iff.mpr hy)]
  simp

private theorem free_weight_eq_bonds {r : ℕ} (β : ℝ) (σ : BoxConfig r) :
    weight β .free σ = Real.exp (∑ b ∈ boxBonds r,
      β * (localSpin .free σ b.1 * localSpin .free σ (boxBondTarget b))) := by
  unfold weight boxBonds
  have hneg (x : ↥(box r)) (j : Fin 3) :
      (if x.val - Pi.single j (1 : ℤ) ∈ box r then 0
        else localSpin .free σ (x.val - Pi.single j 1)) = 0 := by
    split <;> simp [localSpin, *]
  simp only [hneg, add_zero, Finset.mul_sum, Finset.sum_filter, Finset.sum_product]
  congr 1
  refine Finset.sum_bij (fun x _ => x.val) (fun x _ => x.property) ?_ ?_ ?_
  · exact fun _ _ _ _ h => Subtype.ext h
  · exact fun x hx => ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
  intro x _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hx : x.val + Pi.single j (1 : ℤ) ∈ box r
  · simp [boxBondTarget, hx]
  · rw [show localSpin .free σ (x.val + Pi.single j (1 : ℤ)) = 0 by simp [localSpin, hx]]
    simp [boxBondTarget, hx]

private theorem boltzmann_boxBonds {r : ℕ} (β : ℝ) (σ : BoxConfig r) :
    FiniteSpin.boltzmann (boxBonds r) (bondExponents r) (fun _ => β) σ =
      weight β .free σ := by
  rw [free_weight_eq_bonds, FiniteSpin.boltzmann]
  congr 1
  exact Finset.sum_congr rfl fun b hb => by rw [monomial_bondExponents hb]

/-- Rewrite a box expectation of a spin monomial as the finite-model expectation. -/
theorem expectation_boxBonds_eq {r : ℕ} (β : ℝ) (p : ↥(box r) → ℕ)
    (f : BoxConfig r → ℝ) (hf : ∀ σ, FiniteSpin.monomial p σ = f σ) :
    FiniteSpin.expectation (boxBonds r) (bondExponents r) (fun _ => β) p =
      boxExpectation r β .free f := by
  unfold FiniteSpin.expectation FiniteSpin.numerator boxExpectation
  simp_rw [boltzmann_boxBonds, hf, FiniteSpin.monomial_zero, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => mul_comm _ _

/-- Nonnegativity of a free-box spin-product moment at a nonnegative inverse temperature. -/
theorem boxSpinProductMoment_nonneg {β : ℝ} (hβ : 0 ≤ β) {r : ℕ} {sites : Finset Site}
    (hs : sites ⊆ box r) : 0 ≤ boxSpinProductMoment β r sites := by
  unfold boxSpinProductMoment
  rw [← expectation_boxBonds_eq β _ _ (monomial_siteExponents hs), FiniteSpin.expectation]
  exact div_nonneg (FiniteSpin.numerator_nonneg _ _ _ (fun _ _ => hβ) _)
    (FiniteSpin.partition_pos _ _ _).le

private def tupleExponents (r : ℕ) {n : ℕ} (z : Fin n → Site) : ↥(box r) → ℕ :=
  ∑ i, siteExponents r {z i}

private theorem monomial_tupleExponents {r n : ℕ} {z : Fin n → Site}
    (hz : ∀ i, z i ∈ box r) (σ : BoxConfig r) :
    FiniteSpin.monomial (tupleExponents r z) σ = ∏ i, localSpin .free σ (z i) := by
  rw [tupleExponents, FiniteSpin.monomial_sum]
  exact Finset.prod_congr rfl fun i _ => by
    rw [monomial_siteExponents (Finset.singleton_subset_iff.mpr (hz i)), Finset.prod_singleton]

/-- The same finite-box inequality for a tuple of spins, allowing repeated sites. -/
theorem boxTupleMoment_nonneg (β : ℝ) (hβ : 0 ≤ β) (r : ℕ) {n : ℕ}
    (z : Fin n → Site) (hz : ∀ i, z i ∈ box r) :
    0 ≤ boxExpectation r β .free (fun σ => ∏ i, localSpin .free σ (z i)) := by
  rw [← expectation_boxBonds_eq β _ _ (monomial_tupleExponents hz), FiniteSpin.expectation]
  exact div_nonneg (FiniteSpin.numerator_nonneg _ _ _ (fun _ _ => hβ) _)
    (FiniteSpin.partition_pos _ _ _).le

private def shiftBond (d : Site) : BoxBond ↪ BoxBond :=
  (Equiv.prodCongr (Equiv.addRight d) (Equiv.refl (Fin 3))).toEmbedding

private theorem shiftBond_fst (d : Site) (b : BoxBond) : (shiftBond d b).1 = b.1 + d := rfl

private theorem shiftBond_target (d : Site) (b : BoxBond) :
    boxBondTarget (shiftBond d b) = boxBondTarget b + d := by
  change b.1 + d + Pi.single b.2 1 = b.1 + Pi.single b.2 1 + d
  ac_rfl

private theorem shiftBond_mem {r R : ℕ} {d : Site}
    (hMap : ∀ x ∈ box r, x + d ∈ box R) {b : BoxBond} (hb : b ∈ boxBonds r) :
    shiftBond d b ∈ boxBonds R := by
  obtain ⟨hx, hy⟩ := mem_boxBonds.mp hb
  exact mem_boxBonds.mpr ⟨hMap _ hx, by rw [shiftBond_target]; exact hMap _ hy⟩

private def shiftSite {r R : ℕ} (d : Site) (hMap : ∀ x ∈ box r, x + d ∈ box R) :
    ↥(box r) ↪ ↥(box R) where
  toFun x := ⟨x.val + d, hMap x.val x.property⟩
  inj' _ _ h := Subtype.ext (add_right_cancel (congrArg Subtype.val h))

private theorem localSpin_shift {r R : ℕ} {d : Site}
    (hMap : ∀ x ∈ box r, x + d ∈ box R) (σ : BoxConfig R) {x : Site} (hx : x ∈ box r) :
    localSpin .free σ (x + d) = localSpin .free (σ ∘ shiftSite d hMap) x := by
  simp only [localSpin, dite_eq_left hx, dite_eq_left (hMap _ hx), Function.comp_apply]
  rfl

private theorem boltzmann_shiftBoxBonds {r R : ℕ} (β : ℝ) (d : Site)
    (hMap : ∀ x ∈ box r, x + d ∈ box R) (σ : BoxConfig R) :
    FiniteSpin.boltzmann ((boxBonds r).map (shiftBond d)) (bondExponents R) (fun _ => β) σ =
      weight β .free (σ ∘ shiftSite d hMap) := by
  rw [FiniteSpin.boltzmann, free_weight_eq_bonds]
  congr 1
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨hx, hy⟩ := mem_boxBonds.mp hb
  rw [monomial_bondExponents (shiftBond_mem hMap hb), shiftBond_fst, shiftBond_target,
    localSpin_shift hMap σ hx, localSpin_shift hMap σ hy]

private theorem shiftSites_subset {r R : ℕ} (d : Site)
    (hMap : ∀ x ∈ box r, x + d ∈ box R) {sites : Finset Site} (hs : sites ⊆ box r) :
    sites.map (Equiv.addRight d).toEmbedding ⊆ box R := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  exact hMap _ (hs hy)

private theorem monomial_shiftSites {r R : ℕ} (d : Site) (hMap : ∀ x ∈ box r, x + d ∈ box R)
    {sites : Finset Site} (hs : sites ⊆ box r) (σ : BoxConfig R) :
    FiniteSpin.monomial (siteExponents R (sites.map (Equiv.addRight d).toEmbedding)) σ =
      ∏ x ∈ sites, localSpin .free (σ ∘ shiftSite d hMap) x := by
  rw [monomial_siteExponents (shiftSites_subset d hMap hs) σ, Finset.prod_map]
  exact Finset.prod_congr rfl fun x hx => localSpin_shift hMap σ (hs hx)

private theorem expectation_shiftBoxBonds_eq {r R : ℕ} (β : ℝ) (d : Site)
    (hMap : ∀ x ∈ box r, x + d ∈ box R) (p : ↥(box R) → ℕ) (f : BoxConfig r → ℝ)
    (hf : ∀ σ, FiniteSpin.monomial p σ = f (σ ∘ shiftSite d hMap)) :
    FiniteSpin.expectation ((boxBonds r).map (shiftBond d)) (bondExponents R) (fun _ => β)
      p = boxExpectation r β .free f := by
  unfold FiniteSpin.expectation FiniteSpin.numerator boxExpectation
  simp_rw [boltzmann_shiftBoxBonds β d hMap, hf, FiniteSpin.monomial_zero, mul_one]
  let F (τ : BoxConfig r) := f τ * weight β .free τ
  let G (τ : BoxConfig r) := weight β .free τ
  simp_rw [mul_comm (weight β .free ( _ ∘ shiftSite d hMap))]
  change ((∑ σ : BoxConfig R, F (σ ∘ shiftSite d hMap)) /
    ∑ σ : BoxConfig R, G (σ ∘ shiftSite d hMap)) = (∑ τ, F τ) / ∑ τ, G τ
  obtain ⟨c, hc, hsum⟩ := sum_pullbackBoxConfig (shiftSite d hMap)
  rw [hsum F, hsum G, mul_div_mul_left _ _ hc.ne']

private theorem map_shiftBond_subset {r R : ℕ} {d : Site}
    (hMap : ∀ x ∈ box r, x + d ∈ box R) : (boxBonds r).map (shiftBond d) ⊆ boxBonds R := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
  exact shiftBond_mem hMap ha

/-- Increasing the volume, with an optional translation of the smaller box, increases
every supported spin-product expectation. -/
theorem boxSpinProductMoment_shift_le {β : ℝ} (hβ : 0 ≤ β) {r R : ℕ} (d : Site)
    (hMap : ∀ x ∈ box r, x + d ∈ box R) {sites : Finset Site} (hs : sites ⊆ box r) :
    boxSpinProductMoment β r sites ≤
      boxSpinProductMoment β R (sites.map (Equiv.addRight d).toEmbedding) := by
  unfold boxSpinProductMoment
  rw [← expectation_shiftBoxBonds_eq β d hMap _ _ (monomial_shiftSites d hMap hs),
    ← expectation_boxBonds_eq β _ _ (monomial_siteExponents (shiftSites_subset d hMap hs))]
  exact FiniteSpin.expectation_mono (map_shiftBond_subset hMap) _ _ (fun _ _ => hβ) _

/-- The shifted-box comparison for a tuple, with repeated sites allowed. -/
theorem boxTupleMoment_shift_le {β : ℝ} (hβ : 0 ≤ β) {r R : ℕ} (d : Site)
    (hMap : ∀ x ∈ box r, x + d ∈ box R) {n : ℕ} (z : Fin n → Site)
    (hz : ∀ i, z i ∈ box r) :
    boxExpectation r β .free (fun σ => ∏ i, localSpin .free σ (z i)) ≤
      boxExpectation R β .free (fun σ => ∏ i, localSpin .free σ (z i + d)) := by
  have hZ (i : Fin n) : z i + d ∈ box R := hMap _ (hz i)
  have hMono (σ : BoxConfig R) :
      FiniteSpin.monomial (tupleExponents R (fun i => z i + d)) σ =
        ∏ i, localSpin .free (σ ∘ shiftSite d hMap) (z i) := by
    rw [monomial_tupleExponents hZ]
    exact Finset.prod_congr rfl fun i _ => localSpin_shift hMap σ (hz i)
  rw [← expectation_shiftBoxBonds_eq β d hMap _ _ hMono,
    ← expectation_boxBonds_eq β _ _ (monomial_tupleExponents hZ)]
  exact FiniteSpin.expectation_mono (map_shiftBond_subset hMap) _ _ (fun _ _ => hβ) _

/-- Free-box correlations increase with volume at every nonnegative inverse temperature. -/
theorem freeBoxMomentMonotonicity {β : ℝ} (hβ : 0 ≤ β) : FreeBoxMomentMonotonicity β := by
  intro sites r R hrR hs
  have hMap : ∀ x ∈ box r, x + (0 : Site) ∈ box R := by
    intro x hx
    simpa only [add_zero] using box_subset_of_le hrR hx
  have he : (Equiv.addRight (0 : Site)).toEmbedding = Function.Embedding.refl Site := by
    ext1 x
    exact add_zero x
  simpa only [he, Finset.map_refl] using boxSpinProductMoment_shift_le hβ 0 hMap hs

/-- The critical threshold is nonnegative, including when its defining set is empty. -/
theorem criticalBeta_nonneg : 0 ≤ criticalBeta := by
  exact Real.sInf_nonneg fun _ h => h.1

/-- The critical free-box law exists. -/
theorem criticalState_nonempty : Nonempty CriticalState :=
  exists_criticalState (freeBoxMomentMonotonicity criticalBeta_nonneg)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
