module

public import NonzeroQFT.OSPositivity
import NonzeroQFT.SelectionSymmetry

/-! Splitting a finite box configuration across the lattice time-zero plane. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators

@[simp] theorem latticeTimeReflection_apply_zero (x : Site) :
    latticeTimeReflection x 0 = -x 0 := by
  simp [latticeTimeReflection]

theorem latticeTimeReflection_apply_ne (x : Site) {j : Fin 3} (hj : j ≠ 0) :
    latticeTimeReflection x j = x j := by
  simp [latticeTimeReflection, hj]

@[simp] theorem latticeTimeReflection_apply_apply (x : Site) :
    latticeTimeReflection (latticeTimeReflection x) = x :=
  latticeTimeReflection.symm_apply_apply x

theorem latticeTimeReflection_fixed_of_zero (x : Site) (hx : x 0 = 0) :
    latticeTimeReflection x = x := by
  funext j
  by_cases hj : j = 0
  · subst j
    simp [hx]
  · exact latticeTimeReflection_apply_ne x hj

theorem reflection_mem_box_iff (r : ℕ) (x : Site) :
    latticeTimeReflection x ∈ box r ↔ x ∈ box r := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  apply forall_congr'
  intro j
  by_cases hj : j = 0
  · subst j
    simp only [latticeTimeReflection_apply_zero]
    omega
  · simp only [latticeTimeReflection_apply_ne x hj]

/-- Site reflection as an equivalence of the sites inside the same box. -/
def reflectionBoxSite (r : ℕ) : ↥(box r) ≃ ↥(box r) where
  toFun x := ⟨latticeTimeReflection x.val, (reflection_mem_box_iff r x.val).mpr x.property⟩
  invFun x := ⟨latticeTimeReflection x.val, (reflection_mem_box_iff r x.val).mpr x.property⟩
  left_inv x := Subtype.ext (latticeTimeReflection_apply_apply x.val)
  right_inv x := Subtype.ext (latticeTimeReflection_apply_apply x.val)

@[simp] theorem reflectionBoxSite_val (r : ℕ) (x : ↥(box r)) :
    (reflectionBoxSite r x).val = latticeTimeReflection x.val := rfl

@[simp] theorem reflectionBoxSite_apply_apply (r : ℕ) (x : ↥(box r)) :
    reflectionBoxSite r (reflectionBoxSite r x) = x :=
  (reflectionBoxSite r).symm_apply_apply x

/-- Reflecting a free-box configuration reflects the lattice argument of its spin. -/
theorem localSpin_reflectionBoxSite {r : ℕ} (σ : BoxConfig r) (x : Site) :
    localSpin .free (σ ∘ reflectionBoxSite r) x =
      localSpin .free σ (latticeTimeReflection x) := by
  by_cases hx : x ∈ box r
  · simp only [localSpin, dite_eq_left hx, dite_eq_left ((reflection_mem_box_iff r x).mpr hx),
      Function.comp_apply]
    rfl
  · simp only [localSpin, dite_eq_right hx, dite_eq_right (mt (reflection_mem_box_iff r x).mp hx)]

private theorem latticeTimeReflection_add (x y : Site) :
    latticeTimeReflection (x + y) = latticeTimeReflection x + latticeTimeReflection y := by
  funext j
  by_cases hj : j = 0
  · simp [latticeTimeReflection, hj, add_comm]
  · simp [latticeTimeReflection, hj]

private theorem latticeTimeReflection_sub (x y : Site) :
    latticeTimeReflection (x - y) = latticeTimeReflection x - latticeTimeReflection y := by
  funext j
  by_cases hj : j = 0
  · simp [latticeTimeReflection, hj, sub_eq_add_neg, add_comm]
  · simp [latticeTimeReflection, hj]

private theorem latticeTimeReflection_single (j : Fin 3) (a : ℤ) :
    latticeTimeReflection (Pi.single j a) = Pi.single j (if j = 0 then -a else a) := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [latticeTimeReflection]
  · simp [latticeTimeReflection, hk]

/-- Site reflection preserves the free Gibbs weight. -/
theorem weight_free_reflectionBoxSite {r : ℕ} (β : ℝ) (σ : BoxConfig r) :
    weight β .free (σ ∘ reflectionBoxSite r) = weight β .free σ := by
  refine weight_eq_of_neighborPerm latticeTimeReflection (Equiv.refl (Fin 3)) ?_
    (reflection_mem_box_iff r) β σ
  intro x j
  by_cases hj : j = 0
  · right
    constructor
    · rw [Equiv.refl_apply, latticeTimeReflection_add, latticeTimeReflection_single, ite_eq_left hj,
        Pi.single_neg, sub_eq_add_neg]
    · rw [Equiv.refl_apply, latticeTimeReflection_sub, latticeTimeReflection_single, ite_eq_left hj,
        Pi.single_neg, sub_neg_eq_add]
  · left
    simp [latticeTimeReflection_add, latticeTimeReflection_sub, latticeTimeReflection_single, hj]

/-- Configurations on the sites of the box fixed by reflection. -/
abbrev ZeroBoxConfig (r : ℕ) := {x : ↥(box r) // x.val 0 = 0} → Bool

/-- Configurations on the strictly positive-time sites of the box. -/
abbrev PositiveBoxConfig (r : ℕ) := {x : ↥(box r) // 0 < x.val 0} → Bool

/-- A negative-time site represented by its positive-time reflection. -/
def reflectedPositiveBoxSite {r : ℕ} (x : ↥(box r)) (hx : x.val 0 < 0) :
    {x : ↥(box r) // 0 < x.val 0} :=
  ⟨reflectionBoxSite r x, by
    simpa only [reflectionBoxSite_val, latticeTimeReflection_apply_zero] using neg_pos.mpr hx⟩

/-- Assemble a box configuration from its fixed layer and its two halves,
with the negative half indexed by reflected sites. -/
def glueBoxConfig {r : ℕ} (z : ZeroBoxConfig r) (p n : PositiveBoxConfig r) : BoxConfig r :=
  fun x => if hzero : x.val 0 = 0 then z ⟨x, hzero⟩
    else if hpos : 0 < x.val 0 then p ⟨x, hpos⟩
    else n (reflectedPositiveBoxSite x (lt_of_le_of_ne (le_of_not_gt hpos) hzero))

@[simp] theorem glueBoxConfig_zero {r : ℕ} (z : ZeroBoxConfig r) (p n : PositiveBoxConfig r)
    (x : ↥(box r)) (hx : x.val 0 = 0) : glueBoxConfig z p n x = z ⟨x, hx⟩ := by
  simp [glueBoxConfig, hx]

@[simp] theorem glueBoxConfig_pos {r : ℕ} (z : ZeroBoxConfig r) (p n : PositiveBoxConfig r)
    (x : ↥(box r)) (hx : 0 < x.val 0) : glueBoxConfig z p n x = p ⟨x, hx⟩ := by
  simp [glueBoxConfig, ne_of_gt hx, hx]

@[simp] theorem glueBoxConfig_neg {r : ℕ} (z : ZeroBoxConfig r) (p n : PositiveBoxConfig r)
    (x : ↥(box r)) (hx : x.val 0 < 0) :
    glueBoxConfig z p n x = n (reflectedPositiveBoxSite x hx) := by
  simp [glueBoxConfig, ne_of_lt hx, not_lt_of_ge hx.le]

/-- A nonnegative-time spin depends on the fixed layer and positive configuration. -/
theorem localSpin_glueBoxConfig_eq_of_nonneg {r : ℕ} (z : ZeroBoxConfig r)
    (p n n' : PositiveBoxConfig r) (x : Site) (hx : 0 ≤ x 0) :
    localSpin .free (glueBoxConfig z p n) x = localSpin .free (glueBoxConfig z p n') x := by
  by_cases hbox : x ∈ box r
  · let i : ↥(box r) := ⟨x, hbox⟩
    simp only [localSpin, dite_eq_left hbox]
    change (if glueBoxConfig z p n i then (1 : ℝ) else -1) =
      if glueBoxConfig z p n' i then (1 : ℝ) else -1
    rcases eq_or_lt_of_le hx with hzero | hpos
    · rw [glueBoxConfig_zero _ _ _ _ hzero.symm, glueBoxConfig_zero _ _ _ _ hzero.symm]
    · rw [glueBoxConfig_pos _ _ _ _ hpos, glueBoxConfig_pos _ _ _ _ hpos]
  · simp only [localSpin, dite_eq_right hbox]

/-- A nonpositive-time spin depends on the fixed layer and negative configuration. -/
theorem localSpin_glueBoxConfig_eq_of_nonpos {r : ℕ} (z : ZeroBoxConfig r)
    (p p' n : PositiveBoxConfig r) (x : Site) (hx : x 0 ≤ 0) :
    localSpin .free (glueBoxConfig z p n) x = localSpin .free (glueBoxConfig z p' n) x := by
  by_cases hbox : x ∈ box r
  · let i : ↥(box r) := ⟨x, hbox⟩
    simp only [localSpin, dite_eq_left hbox]
    change (if glueBoxConfig z p n i then (1 : ℝ) else -1) =
      if glueBoxConfig z p' n i then (1 : ℝ) else -1
    rcases lt_or_eq_of_le hx with hneg | hzero
    · rw [glueBoxConfig_neg _ _ _ _ hneg, glueBoxConfig_neg _ _ _ _ hneg]
    · rw [glueBoxConfig_zero _ _ _ _ hzero, glueBoxConfig_zero _ _ _ _ hzero]
  · simp only [localSpin, dite_eq_right hbox]

/-- Reflection exchanges the two half-box configurations and fixes the middle layer. -/
theorem glueBoxConfig_reflect {r : ℕ} (z : ZeroBoxConfig r) (p n : PositiveBoxConfig r) :
    glueBoxConfig z p n ∘ reflectionBoxSite r = glueBoxConfig z n p := by
  funext x
  change glueBoxConfig z p n (reflectionBoxSite r x) = glueBoxConfig z n p x
  rcases lt_trichotomy (x.val 0) 0 with hx | hx | hx
  · have hpos : 0 < (reflectionBoxSite r x).val 0 := by simpa using neg_pos.mpr hx
    rw [glueBoxConfig_pos _ _ _ _ hpos, glueBoxConfig_neg _ _ _ _ hx]
    rfl
  · have hfix : reflectionBoxSite r x = x :=
      Subtype.ext (latticeTimeReflection_fixed_of_zero x.val hx)
    rw [hfix, glueBoxConfig_zero _ _ _ _ hx, glueBoxConfig_zero _ _ _ _ hx]
  · have hneg : (reflectionBoxSite r x).val 0 < 0 := by simpa using neg_neg_of_pos hx
    rw [glueBoxConfig_neg _ _ _ _ hneg, glueBoxConfig_pos _ _ _ _ hx]
    congr 1
    exact Subtype.ext (reflectionBoxSite_apply_apply r x)

/-- A configuration splits uniquely into its fixed layer, positive half,
and reflected negative half. -/
def reflectionSplit (r : ℕ) : BoxConfig r ≃ ZeroBoxConfig r × (PositiveBoxConfig r × PositiveBoxConfig r)
    where
  toFun σ := (fun x => σ x.val, fun x => σ x.val, fun x => σ (reflectionBoxSite r x.val))
  invFun c := glueBoxConfig c.1 c.2.1 c.2.2
  left_inv σ := by
    funext x
    change glueBoxConfig (fun x => σ x.val) (fun x => σ x.val)
      (fun x => σ (reflectionBoxSite r x.val)) x = σ x
    rcases lt_trichotomy (x.val 0) 0 with hx | hx | hx
    · rw [glueBoxConfig_neg _ _ _ _ hx]
      exact congrArg σ (reflectionBoxSite_apply_apply r x)
    · exact glueBoxConfig_zero _ _ _ _ hx
    · exact glueBoxConfig_pos _ _ _ _ hx
  right_inv := by
    rintro ⟨z, p, n⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext x
      exact glueBoxConfig_zero _ _ _ _ x.property
    · funext x
      exact glueBoxConfig_pos _ _ _ _ x.property
    · funext x
      change glueBoxConfig z p n (reflectionBoxSite r x.val) = n x
      have hx : (reflectionBoxSite r x.val).val 0 < 0 := by
        simpa using neg_neg_of_pos x.property
      rw [glueBoxConfig_neg _ _ _ _ hx]
      congr 1
      exact Subtype.ext (reflectionBoxSite_apply_apply r x.val)

/-- Reindex a sum over box configurations as three nested sums over the split configurations. -/
theorem sum_boxConfig_eq_sum_glueBoxConfig {A : Type*} [AddCommMonoid A]
    (r : ℕ) (f : BoxConfig r → A) :
    (∑ σ : BoxConfig r, f σ) =
      ∑ z : ZeroBoxConfig r, ∑ p : PositiveBoxConfig r, ∑ n : PositiveBoxConfig r,
        f (glueBoxConfig z p n) := by
  let g : ZeroBoxConfig r × (PositiveBoxConfig r × PositiveBoxConfig r) → A :=
    fun c => f (glueBoxConfig c.1 c.2.1 c.2.2)
  calc
    _ = ∑ c, g c := (Fintype.sum_equiv (reflectionSplit r).symm g f (fun _ => rfl)).symm
    _ = _ := by simp only [Fintype.sum_prod_type, g]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
