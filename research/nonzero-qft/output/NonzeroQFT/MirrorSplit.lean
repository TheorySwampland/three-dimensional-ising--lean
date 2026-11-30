module

public import NonzeroQFT.SelectionSymmetry

/-! Splitting free lattice boxes across a symmetry plane through the origin. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators

/-- A reflection preserving each cubic box and its free Gibbs weight. The integer
height distinguishes the half-spaces. No lattice edge joins their strict interiors. -/
structure LatticeMirror where
  site : Site ≃ Site
  height : Site → ℤ
  invol : Function.Involutive site
  height_site : ∀ x, height (site x) = -height x
  fixed : ∀ x, height x = 0 → site x = x
  mem_box : ∀ r x, site x ∈ box r ↔ x ∈ box r
  edge : ∀ x (j : Fin 3),
    (0 ≤ height x ∧ 0 ≤ height (x + Pi.single j 1)) ∨
    (height x ≤ 0 ∧ height (x + Pi.single j 1) ≤ 0)
  weight_invariant : ∀ r (β : ℝ) (σ : BoxConfig r),
    weight β .free (boxConfigEquiv site (mem_box r) σ) = weight β .free σ

namespace LatticeMirror

variable (m : LatticeMirror)

/-- Restrict the site reflection to a box. -/
def boxSite (r : ℕ) : ↥(box r) ≃ ↥(box r) := boxSiteEquiv m.site (m.mem_box r)

@[simp] theorem boxSite_val (r : ℕ) (x : ↥(box r)) : (m.boxSite r x).val = m.site x.val := rfl

@[simp] theorem boxSite_apply_apply (r : ℕ) (x : ↥(box r)) : m.boxSite r (m.boxSite r x) = x :=
  Subtype.ext (m.invol x.val)

/-- A spin evaluated after reflection is the original spin at the reflected site. -/
theorem localSpin_reflect {r : ℕ} (σ : BoxConfig r) (x : Site) :
    localSpin .free (σ ∘ m.boxSite r) x = localSpin .free σ (m.site x) :=
  localSpin_boxConfigEquiv m.site (m.mem_box r) σ x

/-- Configurations on the sites of the box fixed by reflection. -/
abbrev ZeroConfig (r : ℕ) := {x : ↥(box r) // m.height x.val = 0} → Bool

/-- Configurations on the box sites of strictly positive height. -/
abbrev PositiveConfig (r : ℕ) := {x : ↥(box r) // 0 < m.height x.val} → Bool

/-- A site of negative height represented by its reflection in the positive half. -/
def reflectedPositive {r : ℕ} (x : ↥(box r)) (hx : m.height x.val < 0) :
    {x : ↥(box r) // 0 < m.height x.val} :=
  ⟨m.boxSite r x, by
    simpa only [boxSite_val, m.height_site] using neg_pos.mpr hx⟩

/-- Assemble a box configuration from its fixed layer and its two halves,
with the negative half indexed by reflected sites. -/
def glue {r : ℕ} (z : m.ZeroConfig r) (p n : m.PositiveConfig r) : BoxConfig r :=
  fun x => if hzero : m.height x.val = 0 then z ⟨x, hzero⟩
    else if hpos : 0 < m.height x.val then p ⟨x, hpos⟩
    else n (m.reflectedPositive x (lt_of_le_of_ne (le_of_not_gt hpos) hzero))

@[simp] theorem glue_zero {r : ℕ} (z : m.ZeroConfig r) (p n : m.PositiveConfig r)
    (x : ↥(box r)) (hx : m.height x.val = 0) : m.glue z p n x = z ⟨x, hx⟩ := by
  simp [glue, hx]

@[simp] theorem glue_pos {r : ℕ} (z : m.ZeroConfig r) (p n : m.PositiveConfig r)
    (x : ↥(box r)) (hx : 0 < m.height x.val) : m.glue z p n x = p ⟨x, hx⟩ := by
  simp [glue, ne_of_gt hx, hx]

@[simp] theorem glue_neg {r : ℕ} (z : m.ZeroConfig r) (p n : m.PositiveConfig r)
    (x : ↥(box r)) (hx : m.height x.val < 0) :
    m.glue z p n x = n (m.reflectedPositive x hx) := by
  simp [glue, ne_of_lt hx, not_lt_of_ge hx.le]

/-- For a fixed middle layer and negative half, gluing preserves infima. -/
theorem glue_inf {r : ℕ} (z : m.ZeroConfig r) (p q b : m.PositiveConfig r) :
    m.glue z p b ⊓ m.glue z q b = m.glue z (p ⊓ q) b := by
  funext x
  rcases lt_trichotomy (m.height x.val) 0 with hx | hx | hx
  · simp only [Pi.inf_apply, m.glue_neg _ _ _ x hx, inf_idem]
  · simp only [Pi.inf_apply, m.glue_zero _ _ _ x hx, inf_idem]
  · simp only [Pi.inf_apply, m.glue_pos _ _ _ x hx]

/-- For a fixed middle layer and negative half, gluing preserves suprema. -/
theorem glue_sup {r : ℕ} (z : m.ZeroConfig r) (p q b : m.PositiveConfig r) :
    m.glue z p b ⊔ m.glue z q b = m.glue z (p ⊔ q) b := by
  funext x
  rcases lt_trichotomy (m.height x.val) 0 with hx | hx | hx
  · simp only [Pi.sup_apply, m.glue_neg _ _ _ x hx, sup_idem]
  · simp only [Pi.sup_apply, m.glue_zero _ _ _ x hx, sup_idem]
  · simp only [Pi.sup_apply, m.glue_pos _ _ _ x hx]

/-- A spin at nonnegative height depends on the fixed layer and positive configuration. -/
theorem localSpin_glue_eq_of_nonneg {r : ℕ} (z : m.ZeroConfig r)
    (p n n' : m.PositiveConfig r) (x : Site) (hx : 0 ≤ m.height x) :
    localSpin .free (m.glue z p n) x = localSpin .free (m.glue z p n') x := by
  by_cases hbox : x ∈ box r
  · let i : ↥(box r) := ⟨x, hbox⟩
    simp only [localSpin, dite_eq_left hbox]
    change (if m.glue z p n i then (1 : ℝ) else -1) =
      if m.glue z p n' i then (1 : ℝ) else -1
    rcases eq_or_lt_of_le hx with hzero | hpos
    · rw [m.glue_zero _ _ _ _ hzero.symm, m.glue_zero _ _ _ _ hzero.symm]
    · rw [m.glue_pos _ _ _ _ hpos, m.glue_pos _ _ _ _ hpos]
  · simp only [localSpin, dite_eq_right hbox]

/-- A spin at nonpositive height depends on the fixed layer and negative configuration. -/
theorem localSpin_glue_eq_of_nonpos {r : ℕ} (z : m.ZeroConfig r)
    (p p' n : m.PositiveConfig r) (x : Site) (hx : m.height x ≤ 0) :
    localSpin .free (m.glue z p n) x = localSpin .free (m.glue z p' n) x := by
  by_cases hbox : x ∈ box r
  · let i : ↥(box r) := ⟨x, hbox⟩
    simp only [localSpin, dite_eq_left hbox]
    change (if m.glue z p n i then (1 : ℝ) else -1) =
      if m.glue z p' n i then (1 : ℝ) else -1
    rcases lt_or_eq_of_le hx with hneg | hzero
    · rw [m.glue_neg _ _ _ _ hneg, m.glue_neg _ _ _ _ hneg]
    · rw [m.glue_zero _ _ _ _ hzero, m.glue_zero _ _ _ _ hzero]
  · simp only [localSpin, dite_eq_right hbox]

/-- Reflection exchanges the two half-box configurations and fixes the middle layer. -/
theorem glue_reflect {r : ℕ} (z : m.ZeroConfig r) (p n : m.PositiveConfig r) :
    m.glue z p n ∘ m.boxSite r = m.glue z n p := by
  funext x
  change m.glue z p n (m.boxSite r x) = m.glue z n p x
  rcases lt_trichotomy (m.height x.val) 0 with hx | hx | hx
  · have hpos : 0 < m.height (m.boxSite r x).val := by
      simpa only [boxSite_val, m.height_site] using neg_pos.mpr hx
    rw [m.glue_pos _ _ _ _ hpos, m.glue_neg _ _ _ _ hx]
    rfl
  · have hfix : m.boxSite r x = x :=
      Subtype.ext (m.fixed x.val hx)
    rw [hfix, m.glue_zero _ _ _ _ hx, m.glue_zero _ _ _ _ hx]
  · have hneg : m.height (m.boxSite r x).val < 0 := by
      simpa only [boxSite_val, m.height_site] using neg_neg_of_pos hx
    rw [m.glue_neg _ _ _ _ hneg, m.glue_pos _ _ _ _ hx]
    congr 1
    exact Subtype.ext (m.boxSite_apply_apply r x)

/-- A configuration splits uniquely into its fixed layer, positive half,
and reflected negative half. -/
def splitEquiv (r : ℕ) : BoxConfig r ≃ m.ZeroConfig r × (m.PositiveConfig r × m.PositiveConfig r)
    where
  toFun σ := (fun x => σ x.val, fun x => σ x.val, fun x => σ (m.boxSite r x.val))
  invFun c := m.glue c.1 c.2.1 c.2.2
  left_inv σ := by
    funext x
    change m.glue (fun x => σ x.val) (fun x => σ x.val)
      (fun x => σ (m.boxSite r x.val)) x = σ x
    rcases lt_trichotomy (m.height x.val) 0 with hx | hx | hx
    · rw [m.glue_neg _ _ _ _ hx]
      exact congrArg σ (m.boxSite_apply_apply r x)
    · exact m.glue_zero _ _ _ _ hx
    · exact m.glue_pos _ _ _ _ hx
  right_inv := by
    rintro ⟨z, p, n⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext x
      exact m.glue_zero _ _ _ _ x.property
    · funext x
      exact m.glue_pos _ _ _ _ x.property
    · funext x
      change m.glue z p n (m.boxSite r x.val) = n x
      have hx : m.height (m.boxSite r x.val).val < 0 := by
        simpa only [boxSite_val, m.height_site] using neg_neg_of_pos x.property
      rw [m.glue_neg _ _ _ _ hx]
      congr 1
      exact Subtype.ext (m.boxSite_apply_apply r x.val)

/-- Reindex a sum over box configurations as three nested sums over the split configurations. -/
theorem sum_boxConfig_eq_sum_glue {A : Type*} [AddCommMonoid A]
    (r : ℕ) (f : BoxConfig r → A) :
    (∑ σ : BoxConfig r, f σ) =
      ∑ z : m.ZeroConfig r, ∑ p : m.PositiveConfig r, ∑ n : m.PositiveConfig r,
        f (m.glue z p n) := by
  let g : m.ZeroConfig r × (m.PositiveConfig r × m.PositiveConfig r) → A :=
    fun c => f (m.glue c.1 c.2.1 c.2.2)
  calc
    _ = ∑ c, g c := (Fintype.sum_equiv (m.splitEquiv r).symm g f (fun _ => rfl)).symm
    _ = _ := by simp only [Fintype.sum_prod_type, g]

end LatticeMirror
end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
