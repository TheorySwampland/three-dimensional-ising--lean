module

public import NonzeroQFT.SelectionInput

/-! Coordinate symmetry of the critical two-point function from the free Gibbs weight. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Filter
open scoped BigOperators Topology

/-- A site equivalence preserving a box restricts to an equivalence of its sites. -/
def boxSiteEquiv (e : Site ≃ Site) {r : ℕ}
    (he : ∀ x, e x ∈ box r ↔ x ∈ box r) : ↥(box r) ≃ ↥(box r) where
  toFun i := ⟨e i.val, (he i.val).mpr i.property⟩
  invFun i := ⟨e.symm i.val, (he (e.symm i.val)).mp (by simpa only [Equiv.apply_symm_apply] using i.property)⟩
  left_inv i := Subtype.ext (e.symm_apply_apply i.val)
  right_inv i := Subtype.ext (e.apply_symm_apply i.val)

/-- Pull back a box configuration along a site equivalence preserving that box. -/
def boxConfigEquiv (e : Site ≃ Site) {r : ℕ}
    (he : ∀ x, e x ∈ box r ↔ x ∈ box r) : BoxConfig r ≃ BoxConfig r where
  toFun σ i := σ (boxSiteEquiv e he i)
  invFun σ i := σ ((boxSiteEquiv e he).symm i)
  left_inv σ := by funext i; simp
  right_inv σ := by funext i; simp

private theorem boxCylinderProbability_relabel (β : ℝ) (r : ℕ) (e : Site ≃ Site)
    (he : ∀ x, e x ∈ box r ↔ x ∈ box r)
    (hw : ∀ σ : BoxConfig r, weight β .free (boxConfigEquiv e he σ) = weight β .free σ)
    (sites : Finset Site) (p : ↥sites → Bool) :
    boxCylinderProbability β r (sites.map e.toEmbedding)
      (fun i => p ((Finset.equivMap e.toEmbedding sites).symm i)) =
      boxCylinderProbability β r sites p := by
  classical
  let s := Finset.equivMap e.toEmbedding sites
  unfold boxCylinderProbability boxExpectation
  congr 1
  apply Fintype.sum_equiv (boxConfigEquiv e he)
  intro σ
  rw [hw]
  have hmatch :
      (∀ j : ↥(sites.map e.toEmbedding), ∃ h : j.val ∈ box r,
        σ ⟨j.val, h⟩ = p (s.symm j)) ↔
      (∀ i : ↥sites, ∃ h : i.val ∈ box r, (boxConfigEquiv e he σ) ⟨i.val, h⟩ = p i) := by
    constructor
    · intro h i
      obtain ⟨hi, hspin⟩ := h (s i)
      refine ⟨(he i.val).mp hi, ?_⟩
      rw [Equiv.symm_apply_apply] at hspin
      exact hspin
    · intro h j
      obtain ⟨hi, hspin⟩ := h (s.symm j)
      have hval : e (s.symm j).val = j.val :=
        congrArg Subtype.val (s.apply_symm_apply j)
      refine ⟨hval ▸ (he (s.symm j).val).mpr hi, ?_⟩
      change σ ⟨e (s.symm j).val, _⟩ = _ at hspin
      convert hspin using 2
      exact Subtype.ext hval.symm
  congr 1
  exact if_congr hmatch rfl rfl

/-- Relabeling a cylinder by a box-preserving symmetry of the free Gibbs weight
preserves its probability in the free thermodynamic limit. -/
theorem IsFreeBoundaryState.measureReal_cylinder_relabel {β : ℝ}
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν)
    (e : Site ≃ Site) (he : ∀ (r : ℕ) x, e x ∈ box r ↔ x ∈ box r)
    (hw : ∀ (r : ℕ) (σ : BoxConfig r), weight β .free (boxConfigEquiv e (he r) σ) =
      weight β .free σ) (sites : Finset Site) (p : ↥sites → Bool) :
    ν.toMeasure.real {σ | ∀ i : ↥sites, σ (e i.val) = p i} =
      ν.toMeasure.real {σ | ∀ i : ↥sites, σ i.val = p i} := by
  let s := Finset.equivMap e.toEmbedding sites
  have hevent : {σ : SpinConfiguration |
      ∀ j : ↥(sites.map e.toEmbedding), σ j.val = p (s.symm j)} =
      {σ : SpinConfiguration | ∀ i : ↥sites, σ (e i.val) = p i} := by
    ext σ
    constructor
    · intro h i
      have hspin := h (s i)
      rw [Equiv.symm_apply_apply] at hspin
      exact hspin
    · intro h j
      have hval : e (s.symm j).val = j.val :=
        congrArg Subtype.val (s.apply_symm_apply j)
      simpa only [hval] using h (s.symm j)
  rw [← hevent]
  exact tendsto_nhds_unique (hν (sites.map e.toEmbedding) (fun j => p (s.symm j)))
    ((hν sites p).congr (fun r => (boxCylinderProbability_relabel β r e (he r) (hw r) sites p).symm))


/-- Evaluating a relabeled configuration is equivalent to relabeling the site of evaluation. -/
theorem localSpin_boxConfigEquiv {r : ℕ} (e : Site ≃ Site)
    (he : ∀ x, e x ∈ box r ↔ x ∈ box r) (σ : BoxConfig r) (x : Site) :
    localSpin .free (boxConfigEquiv e he σ) x = localSpin .free σ (e x) := by
  by_cases hx : x ∈ box r
  · simp only [localSpin, dite_eq_left hx, dite_eq_left ((he x).mpr hx)]
    rfl
  · simp only [localSpin, dite_eq_right hx, dite_eq_right (fun h => hx ((he x).mp h))]

private theorem sum_bonds_filter {r : ℕ} (σ : BoxConfig r) (t : Site → Site) :
    (∑ x ∈ (box r).filter (fun x => t x ∈ box r),
        localSpin .free σ x * localSpin .free σ (t x)) =
      ∑ x ∈ box r, localSpin .free σ x * localSpin .free σ (t x) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : t x ∈ box r
  · simp [hx]
  · have hz : localSpin .free σ (t x) = 0 := by simp [localSpin, hx]
    simp [hx, hz]

private theorem sum_bonds_reverse {r : ℕ} (σ : BoxConfig r) (u : Site) :
    (∑ x ∈ box r, localSpin .free σ x * localSpin .free σ (x - u)) =
      ∑ x ∈ box r, localSpin .free σ x * localSpin .free σ (x + u) := by
  rw [← sum_bonds_filter σ (fun x => x - u), ← sum_bonds_filter σ (fun x => x + u)]
  refine Finset.sum_nbij' (fun x => x - u) (fun x => x + u) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.2, by simpa using hx.1⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.2, by simpa using hx.1⟩
  · simp
  · simp
  · simp [mul_comm]

def freeEnergyForward {r : ℕ} (σ : BoxConfig r) : ℝ :=
  ∑ x : ↥(box r), localSpin .free σ x.val * ∑ i : Fin 3,
    localSpin .free σ (x.val + Pi.single i 1)

private def freeEnergySymmetric {r : ℕ} (σ : BoxConfig r) : ℝ :=
  ∑ x : ↥(box r), localSpin .free σ x.val * ∑ i : Fin 3,
    (localSpin .free σ (x.val + Pi.single i 1) +
      localSpin .free σ (x.val - Pi.single i 1))

theorem weight_eq_exp_freeEnergyForward {r : ℕ} (β : ℝ) (σ : BoxConfig r) :
    weight β .free σ = Real.exp (β * freeEnergyForward σ) := by
  unfold weight freeEnergyForward
  apply congrArg Real.exp
  apply congrArg (β * ·)
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg (localSpin .free σ x.val * ·)
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x.val - Pi.single i 1 ∈ box r
  · simp [h]
  · simp [h, localSpin]

private theorem two_mul_freeEnergyForward {r : ℕ} (σ : BoxConfig r) :
    2 * freeEnergyForward σ = freeEnergySymmetric σ := by
  have hreverse :
      (∑ x : ↥(box r), localSpin .free σ x.val * ∑ i : Fin 3,
        localSpin .free σ (x.val - Pi.single i 1)) = freeEnergyForward σ := by
    unfold freeEnergyForward
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset ↥(box r))),
      Finset.sum_comm (s := (Finset.univ : Finset ↥(box r)))]
    apply Finset.sum_congr rfl
    intro i _
    let s := localSpin .free σ
    let u : Site := Pi.single i 1
    change (∑ x : ↥(box r), s x.val * s (x.val - u)) =
      ∑ x : ↥(box r), s x.val * s (x.val + u)
    rw [Finset.sum_coe_sort (box r) (fun x => s x * s (x - u)),
      Finset.sum_coe_sort (box r) (fun x => s x * s (x + u))]
    exact sum_bonds_reverse σ u
  simp only [freeEnergySymmetric, Finset.sum_add_distrib, mul_add, hreverse, two_mul]
  rfl

-- Reversing a coordinate exchanges the two oriented bonds in the symmetric energy.
theorem weight_eq_of_neighborPerm (e : Site ≃ Site) (p : Fin 3 ≃ Fin 3)
    (hstep : ∀ (x : Site) (i : Fin 3),
      (e (x + Pi.single i 1) = e x + Pi.single (p i) 1 ∧
        e (x - Pi.single i 1) = e x - Pi.single (p i) 1) ∨
      (e (x + Pi.single i 1) = e x - Pi.single (p i) 1 ∧
        e (x - Pi.single i 1) = e x + Pi.single (p i) 1))
    {r : ℕ} (he : ∀ x, e x ∈ box r ↔ x ∈ box r) (β : ℝ) (σ : BoxConfig r) :
    weight β .free (boxConfigEquiv e he σ) = weight β .free σ := by
  have hsymm : freeEnergySymmetric (boxConfigEquiv e he σ) = freeEnergySymmetric σ := by
    unfold freeEnergySymmetric
    apply Fintype.sum_equiv (boxSiteEquiv e he)
    intro x
    change localSpin .free (boxConfigEquiv e he σ) x.val * _ =
      localSpin .free σ (e x.val) * _
    rw [localSpin_boxConfigEquiv]
    congr 1
    apply Fintype.sum_equiv p
    intro i
    have hval : (boxSiteEquiv e he x).val = e x.val := rfl
    simp only [hval]
    rw [localSpin_boxConfigEquiv, localSpin_boxConfigEquiv]
    rcases hstep x.val i with h | h
    · rw [h.1, h.2]
    · rw [h.1, h.2, add_comm]
  have henergy : freeEnergyForward (boxConfigEquiv e he σ) = freeEnergyForward σ := by
    apply (mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp
    rw [two_mul_freeEnergyForward, two_mul_freeEnergyForward]
    exact hsymm
  simp only [weight_eq_exp_freeEnergyForward, henergy]


private def pairCylinder (x y : Site) (b : Bool × Bool) : Set SpinConfiguration :=
  {σ | σ x = b.1 ∧ σ y = b.2}

private theorem measurableSet_pairCylinder (x y : Site) (b : Bool × Bool) :
    MeasurableSet (pairCylinder x y b) := by
  change MeasurableSet (((fun σ : SpinConfiguration => σ x) ⁻¹' {b.1}) ∩
    ((fun σ : SpinConfiguration => σ y) ⁻¹' {b.2}))
  exact ((measurable_pi_apply x) (measurableSet_singleton b.1)).inter
    ((measurable_pi_apply y) (measurableSet_singleton b.2))

private def spinPairValue (b : Bool × Bool) : ℝ :=
  (if b.1 then 1 else -1) * (if b.2 then 1 else -1)

private theorem integral_spinProduct_eq_sum (ν : ProbabilityMeasure SpinConfiguration)
    (x y : Site) :
    (∫ σ, spinValue σ x * spinValue σ y ∂ν.toMeasure) =
      ∑ b : Bool × Bool, ν.toMeasure.real (pairCylinder x y b) * spinPairValue b := by
  classical
  have hpointwise (σ : SpinConfiguration) :
      spinValue σ x * spinValue σ y =
        ∑ b : Bool × Bool, (pairCylinder x y b).indicator (fun _ => spinPairValue b) σ := by
    rw [Finset.sum_eq_single (σ x, σ y)]
    · simp [pairCylinder, spinValue, spinPairValue]
    · intro b _ hb
      have hn : σ ∉ pairCylinder x y b := by
        intro h
        exact hb (Prod.ext h.1.symm h.2.symm)
      simp [hn]
    · simp
  simp_rw [hpointwise]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro b _
    rw [integral_indicator (measurableSet_pairCylinder x y b)]
    simp
  · intro b _
    exact (integrable_const _).indicator (measurableSet_pairCylinder x y b)

private theorem integral_spinProduct_relabel (ν : ProbabilityMeasure SpinConfiguration)
    (e : Site ≃ Site)
    (h : ∀ (sites : Finset Site) (p : ↥sites → Bool),
      ν.toMeasure.real {σ | ∀ i : ↥sites, σ (e i.val) = p i} =
        ν.toMeasure.real {σ | ∀ i : ↥sites, σ i.val = p i})
    (x y : Site) :
    (∫ σ, spinValue σ (e x) * spinValue σ (e y) ∂ν.toMeasure) =
      ∫ σ, spinValue σ x * spinValue σ y ∂ν.toMeasure := by
  classical
  by_cases hxy : x = y
  · subst y
    have hs (σ : SpinConfiguration) (z : Site) : spinValue σ z * spinValue σ z = 1 := by
      cases hz : σ z <;> simp [spinValue, hz]
    simp [hs]
  have hyx : y ≠ x := Ne.symm hxy
  rw [integral_spinProduct_eq_sum, integral_spinProduct_eq_sum]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  let sites : Finset Site := {x, y}
  let p : ↥sites → Bool := fun i => if i.val = x then b.1 else b.2
  have hevent (f : Site → Site) :
      {σ : SpinConfiguration | ∀ i : ↥sites, σ (f i.val) = p i} =
        pairCylinder (f x) (f y) b := by
    ext σ
    change (∀ i : ↥sites, σ (f i.val) = p i) ↔ σ (f x) = b.1 ∧ σ (f y) = b.2
    constructor
    · intro hi
      exact ⟨by simpa [p] using hi ⟨x, by simp [sites]⟩,
        by simpa [p, hyx] using hi ⟨y, by simp [sites]⟩⟩
    · intro hi i
      have hm : i.val = x ∨ i.val = y := by
        have hm := i.property
        simpa only [sites, Finset.mem_insert, Finset.mem_singleton] using hm
      rcases hm with hm | hm
      · simpa [p, hm] using hi.1
      · simpa [p, hm, hyx] using hi.2
  have hright : {σ : SpinConfiguration | ∀ i : ↥sites, σ i.val = p i} =
      pairCylinder x y b := hevent id
  rw [← hright, ← hevent e]
  exact h sites p

private theorem spinCorrelation_relabel (ν : CriticalState) (e : Site ≃ Site) (h0 : e 0 = 0)
    (h : ∀ (sites : Finset Site) (p : ↥sites → Bool),
      ν.val.toMeasure.real {σ | ∀ i : ↥sites, σ (e i.val) = p i} =
        ν.val.toMeasure.real {σ | ∀ i : ↥sites, σ i.val = p i})
    (x : Site) : spinCorrelation ν (e x) = spinCorrelation ν x := by
  simpa only [spinCorrelation, h0] using integral_spinProduct_relabel ν.val e h 0 x

private theorem CriticalState.spinCorrelation_relabel_free (ν : CriticalState)
    (e : Site ≃ Site) (h0 : e 0 = 0)
    (he : ∀ (r : ℕ) x, e x ∈ box r ↔ x ∈ box r)
    (hw : ∀ (r : ℕ) (σ : BoxConfig r),
      weight criticalBeta .free (boxConfigEquiv e (he r) σ) =
        weight criticalBeta .free σ)
    (x : Site) : spinCorrelation ν (e x) = spinCorrelation ν x :=
  spinCorrelation_relabel ν e h0 (ν.property.measureReal_cylinder_relabel e he hw) x

/-- Exchange the zeroth and `i`th coordinates of a lattice site. -/
def swapSite (i : Fin 3) : Site ≃ Site where
  toFun x j := x (Equiv.swap 0 i j)
  invFun x j := x (Equiv.swap 0 i j)
  left_inv x := funext fun j => by simp
  right_inv x := funext fun j => by simp

@[simp] theorem swapSite_apply (i : Fin 3) (x : Site) (j : Fin 3) :
    swapSite i x j = x (Equiv.swap 0 i j) := rfl

@[simp] theorem swapSite_mem_box (i : Fin 3) (r : ℕ) (x : Site) :
    swapSite i x ∈ box r ↔ x ∈ box r := by
  simp only [box, Fintype.mem_piFinset, swapSite_apply]
  constructor
  · intro h j
    simpa using h (Equiv.swap 0 i j)
  · intro h j
    exact h _

@[simp] private theorem swapSite_zero (i : Fin 3) : swapSite i 0 = 0 := rfl

@[simp] private theorem swapSite_single (i j : Fin 3) (z : ℤ) :
    swapSite i (Pi.single j z) = Pi.single (Equiv.swap 0 i j) z := by
  ext k
  simp only [swapSite_apply, Pi.single_apply, Equiv.swap_apply_eq_iff]

@[simp] private theorem swapSite_add_single (i : Fin 3) (x : Site) (j : Fin 3) :
    swapSite i (x + Pi.single j 1) = swapSite i x + Pi.single (Equiv.swap 0 i j) 1 := by
  rw [← swapSite_single]
  rfl

@[simp] private theorem swapSite_sub_single (i : Fin 3) (x : Site) (j : Fin 3) :
    swapSite i (x - Pi.single j 1) = swapSite i x - Pi.single (Equiv.swap 0 i j) 1 := by
  rw [← swapSite_single]
  rfl

/-- Negate the specified coordinate of a lattice site. -/
def reflectSite (i : Fin 3) : Site ≃ Site where
  toFun x := Function.update x i (-x i)
  invFun x := Function.update x i (-x i)
  left_inv x := by
    ext j
    by_cases h : j = i
    · simp [h]
    · simp [Function.update_of_ne h]
  right_inv x := by
    ext j
    by_cases h : j = i
    · simp [h]
    · simp [Function.update_of_ne h]

@[simp] private theorem reflectSite_zero (i : Fin 3) : reflectSite i 0 = 0 := by
  ext j
  by_cases h : j = i <;> simp [reflectSite, h]

theorem reflectSite_apply (i : Fin 3) (x : Site) :
    reflectSite i x = Function.update x i (-x i) := rfl

theorem reflectSite_mem_box_iff (i : Fin 3) (r : ℕ) (x : Site) :
    reflectSite i x ∈ box r ↔ x ∈ box r := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor <;> intro h j <;> specialize h j <;> by_cases hj : j = i
  · subst j
    simpa [reflectSite] using And.intro (neg_le_neg h.2) (neg_le_neg h.1)
  · simpa [reflectSite, hj] using h
  · subst j
    simpa [reflectSite] using And.intro (neg_le_neg h.2) (neg_le_neg h.1)
  · simpa [reflectSite, hj] using h

private theorem reflectSite_add_single_of_ne (i j : Fin 3) (hji : j ≠ i) (x : Site) :
    reflectSite i (x + Pi.single j 1) = reflectSite i x + Pi.single j 1 := by
  ext k
  by_cases hk : k = i <;> simp [reflectSite, hk, Ne.symm hji, Pi.single_apply]

private theorem reflectSite_sub_single_of_ne (i j : Fin 3) (hji : j ≠ i) (x : Site) :
    reflectSite i (x - Pi.single j 1) = reflectSite i x - Pi.single j 1 := by
  ext k
  by_cases hk : k = i <;> simp [reflectSite, hk, Ne.symm hji, Pi.single_apply]

private theorem reflectSite_add_single_self (i : Fin 3) (x : Site) :
    reflectSite i (x + Pi.single i 1) = reflectSite i x - Pi.single i 1 := by
  ext k
  by_cases hk : k = i <;> simp [reflectSite, hk]
  omega

private theorem reflectSite_sub_single_self (i : Fin 3) (x : Site) :
    reflectSite i (x - Pi.single i 1) = reflectSite i x + Pi.single i 1 := by
  ext k
  by_cases hk : k = i <;> simp [reflectSite, hk]
  omega

/-- Exchanging two axes preserves the free-box Gibbs weight. -/
theorem weight_swapSite (i : Fin 3) (r : ℕ) (β : ℝ) (σ : BoxConfig r) :
    weight β .free (boxConfigEquiv (swapSite i) (swapSite_mem_box i r) σ) = weight β .free σ :=
  weight_eq_of_neighborPerm (swapSite i) (Equiv.swap 0 i)
    (fun y j => Or.inl ⟨swapSite_add_single i y j, swapSite_sub_single i y j⟩)
    (swapSite_mem_box i r) β σ

/-- Negating one coordinate preserves the free-box Gibbs weight. -/
theorem weight_reflectSite (i : Fin 3) (r : ℕ) (β : ℝ) (σ : BoxConfig r) :
    weight β .free (boxConfigEquiv (reflectSite i) (reflectSite_mem_box_iff i r) σ) =
      weight β .free σ := by
  refine weight_eq_of_neighborPerm (reflectSite i) (Equiv.refl (Fin 3)) ?_
    (reflectSite_mem_box_iff i r) β σ
  intro y j
  by_cases hji : j = i
  · subst j
    exact Or.inr ⟨reflectSite_add_single_self i y, reflectSite_sub_single_self i y⟩
  · exact Or.inl ⟨reflectSite_add_single_of_ne i j hji y, reflectSite_sub_single_of_ne i j hji y⟩

/-- Exchanging the time coordinate with any coordinate preserves the critical two-point function. -/
theorem CriticalState.spinCorrelation_swap (ν : CriticalState) (x : Site) (i : Fin 3) :
    spinCorrelation ν (fun j => x (Equiv.swap 0 i j)) = spinCorrelation ν x :=
  ν.spinCorrelation_relabel_free (swapSite i) (swapSite_zero i) (swapSite_mem_box i)
    (fun r => weight_swapSite i r criticalBeta) x

/-- Negating any coordinate preserves the critical two-point function. -/
theorem CriticalState.spinCorrelation_reflect (ν : CriticalState) (x : Site) (i : Fin 3) :
    spinCorrelation ν (Function.update x i (-x i)) = spinCorrelation ν x :=
  ν.spinCorrelation_relabel_free (reflectSite i) (reflectSite_zero i) (reflectSite_mem_box_iff i)
    (fun r => weight_reflectSite i r criticalBeta) x

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
