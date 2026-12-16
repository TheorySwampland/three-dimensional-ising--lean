module

public import IsingI.Shell.Monotone
import IsingI.Wall.Translate
import NonzeroQFT.MirrorBox
import NonzeroQFT.MirrorSignedGeometry
import NonzeroQFT.SelectionAssociationFinite
import NonzeroQFT.SelectionAssociationWeight

/-! Reflection comparisons for the magnetization due to a finite nonnegative
box field. First condition on the mirror in a symmetric free box. Then enlarge
the original finite graph and translate the mirror to the desired location. -/

@[expose] public section
noncomputable section
namespace IsingI.Shell

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid IsingI.WireBound

private theorem forward_bond {R : ℕ} (σ : BoxConfig R) (x : ↥(box R)) (i : Fin 3) :
    (∑ y : ↥(box R), (if y.val = x.val + Pi.single i 1 then criticalBeta else 0) *
      DSS.sgn (σ x) * DSS.sgn (σ y)) =
      criticalBeta * DSS.sgn (σ x) * localSpin .free σ (x.val + Pi.single i 1) := by
  by_cases h : x.val + Pi.single i 1 ∈ box R
  · rw [Finset.sum_eq_single_of_mem (⟨_, h⟩ : ↥(box R)) (Finset.mem_univ _) ?_]
    · simp [localSpin, h, DSS.sgn]
    · intro y _ hy
      simp [show y.val ≠ x.val + Pi.single i 1 from fun he => hy (Subtype.ext he)]
  · rw [Finset.sum_eq_zero]
    · simp [localSpin, h]
    · intro y _
      have hy : y.val ≠ x.val + Pi.single i 1 := fun he => h (he ▸ y.property)
      simp [hy]

private def tilt {R : ℕ} (h : ↥(box R) → ℝ) (σ : BoxConfig R) : ℝ :=
  Real.exp (∑ x, h x * DSS.sgn (σ x))

private theorem mass_eq {R : ℕ} (h : ↥(box R) → ℝ) (σ : BoxConfig R) :
    DSS.mass (Wall.J (box R)) h σ = weight criticalBeta .free σ * tilt h σ := by
  rw [DSS.mass, DSS.hamiltonian, Real.exp_add, weight_eq_exp_freeEnergyForward]
  refine congrArg (fun u => Real.exp u * tilt h σ) ?_
  rw [freeEnergyForward, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Wall.J, Finset.sum_mul]
  rw [Finset.sum_comm, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [forward_bond]
  simp [localSpin, x.property, DSS.sgn]

private theorem tilt_mono {R : ℕ} {h : ↥(box R) → ℝ} (hh : 0 ≤ h) :
    Monotone (tilt h) := by
  intro σ τ hστ
  exact Real.exp_le_exp.mpr (Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (DSS.sgn_mono (hστ x)) (hh x))

private theorem near_spin (m : LatticeMirror) {R : ℕ} (z : m.ZeroConfig R)
    (p n b : m.PositiveConfig R) (x : ↥(box R)) (hx : 0 ≤ m.height x.val) :
    DSS.sgn (m.glue z p n x) = DSS.sgn (m.glue z p b x) := by
  simpa only [localSpin, dite_eq_left x.property, DSS.sgn] using
    m.localSpin_glue_eq_of_nonneg z p n b x.val hx

private theorem tilt_near (m : LatticeMirror) {R : ℕ} {h : ↥(box R) → ℝ}
    (hs : ∀ x, h x ≠ 0 → 0 ≤ m.height x.val)
    (z : m.ZeroConfig R) (p n b : m.PositiveConfig R) :
    tilt h (m.glue z p n) = tilt h (m.glue z p b) := by
  refine congrArg Real.exp (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : h x = 0
  · simp only [hx, zero_mul]
  · rw [near_spin m z p n b x (hs x hx)]

private theorem split_bound {P : Type*} [Fintype P] [DistribLattice P] [OrderBot P]
    (W A B : P → ℝ) {d : ℝ} (hd : 0 ≤ d) (hW : ∀ p, 0 ≤ W p)
    (hlog : ∀ p n, W p * W n ≤ W (p ⊓ n) * W (p ⊔ n))
    (hA : Monotone A) (hB : Monotone B) :
    (∑ p, ∑ n, W p * W n / d * A p * B n) ≤
      ∑ p, ∑ n, W p * W n / d * A p * B p := by
  calc
    _ = ((∑ p, A p * W p) * (∑ n, B n * W n)) / d := by
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun n _ => by ring
    _ ≤ ((∑ p, W p) * ∑ p, (A p * B p) * W p) / d :=
      div_le_div_of_nonneg_right (sum_mul_le_of_logSupermodular hW hlog hA hB) hd
    _ = _ := by
      rw [mul_comm, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun n _ => by ring

private theorem mean_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (K : V → V → ℝ) (h : V → ℝ) (i : V) :
    DSS.mean K h i =
      (∑ σ : V → Bool, DSS.mass K h σ * DSS.sgn (σ i)) / DSS.part K h := by
  unfold DSS.mean DSS.average
  congr 3
  exact Subsingleton.elim _ _

/-- The field is supported on the closed positive side. Conditional FKG in
that half compares a spin there to its image in the zero-field half. -/
private theorem mean_mirror_le (m : LatticeMirror) {R : ℕ} {h : ↥(box R) → ℝ}
    (hh : 0 ≤ h) (hs : ∀ x, h x ≠ 0 → 0 ≤ m.height x.val)
    (x : ↥(box R)) (hx : 0 ≤ m.height x.val) :
    DSS.mean (Wall.J (box R)) h (m.boxSite R x) ≤ DSS.mean (Wall.J (box R)) h x := by
  classical
  rw [mean_eq_sum, mean_eq_sum]
  apply div_le_div_of_nonneg_right _ (DSS.part_pos _ _).le
  refine (m.sum_boxConfig_eq_sum_glue R (fun σ =>
    DSS.mass (Wall.J (box R)) h σ * DSS.sgn (σ (m.boxSite R x)))).le.trans ?_
  refine le_trans ?_ (m.sum_boxConfig_eq_sum_glue R (fun σ =>
    DSS.mass (Wall.J (box R)) h σ * DSS.sgn (σ x))).symm.le
  refine Finset.sum_le_sum fun z _ => ?_
  let b : m.PositiveConfig R := ⊥
  let W (p : m.PositiveConfig R) := weight criticalBeta .free (m.glue z p b)
  let A (p : m.PositiveConfig R) := tilt h (m.glue z p b)
  let B (p : m.PositiveConfig R) := DSS.sgn (m.glue z p b x)
  have hg : Monotone (fun p : m.PositiveConfig R => m.glue z p b) := by
    intro p n hpn
    apply inf_eq_left.mp
    rw [m.glue_inf, inf_eq_left.mpr hpn]
  have hA : Monotone A := (tilt_mono hh).comp hg
  have hB : Monotone B := fun _ _ hpn => DSS.sgn_mono (hg hpn x)
  have hW (p) : 0 ≤ W p := (Real.exp_pos _).le
  have hlog (p n) : W p * W n ≤ W (p ⊓ n) * W (p ⊔ n) := by
    unfold W
    rw [← m.glue_inf, ← m.glue_sup]
    exact free_weight_logSupermodular criticalBeta_nonneg _ _
  have hmass (p n) : DSS.mass (Wall.J (box R)) h (m.glue z p n) =
      W p * W n / W b * A p := by
    rw [mass_eq, m.weight_factor criticalBeta z p n b, tilt_near m hs z p n b]
  have hfar (p n) : DSS.sgn (m.glue z p n (m.boxSite R x)) = B n := by
    change DSS.sgn ((m.glue z p n ∘ m.boxSite R) x) = _
    rw [m.glue_reflect]
    exact near_spin m z n p b x hx
  have hnear (p n) : DSS.sgn (m.glue z p n x) = B p := near_spin m z p n b x hx
  simp only [hmass, hfar, hnear]
  exact split_bound W A B (hW b) hW hlog hA hB

private theorem mag_box_mirror (m : LatticeMirror) (R : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (o : Site) (r : ℕ) (hs : ∀ y ∈ translate o (box r), 0 ≤ m.height y)
    (x : Site) (hx : m.height x ≤ 0) :
    mag t (box R) o r x ≤ mag t (box R) o r (m.site x) := by
  by_cases h : x ∈ box R
  · have h' := (m.mem_box R x).mpr h
    rw [mag_of_mem t o r h, mag_of_mem t o r h', coupling_eq]
    have hfield (y : ↥(box R)) (hy : boxField t (box R) o r y ≠ 0) : 0 ≤ m.height y.val := by
      apply hs
      by_contra hne
      exact hy (ite_eq_right hne)
    have hpos : 0 ≤ m.height (m.site x) := by rw [m.height_site]; exact neg_nonneg.mpr hx
    have hle := mean_mirror_le m (boxField_nonneg ht (box R) o r) hfield
      (m.boxSite R ⟨x, h⟩) hpos
    rw [m.boxSite_apply_apply] at hle
    exact hle
  · rw [show mag t (box R) o r x = 0 from dite_eq_right h]
    exact mag_nonneg ht _ _ _ _

private theorem translate_mag_le {t : ℝ} (ht : 0 ≤ t) {T S : Finset Site}
    (z : Site) (hz : ∀ x ∈ T, x + z ∈ S) (o : Site) (r : ℕ) (x : Site) :
    mag t T o r x ≤ mag t S (o + z) r (x + z) := by
  by_cases hx : x ∈ T
  · rw [mag_of_mem t o r hx, mag_of_mem t (o + z) r (hz x hx), coupling_eq, coupling_eq]
    refine Wall.translate_mean_le z hz (boxField_nonneg ht T o r)
      (boxField_nonneg ht S (o + z) r) ?_ ⟨x, hx⟩
    intro y
    simp only [boxField, mem_translate, add_sub_add_right_eq_sub, le_refl]
  · rw [show mag t T o r x = 0 from dite_eq_right hx]
    exact mag_nonneg ht _ _ _ _

/-- Move a point towards the field across a translated mirror. Only the
symmetric comparison box needs to contain the reflected point. -/
private theorem translate_mirror (m : LatticeMirror) {t : ℝ} (ht : 0 ≤ t)
    (T : Finset Site) (o : Site) (r : ℕ) (x d : Site)
    (hs : ∀ y ∈ translate o (box r), 0 ≤ m.height (y - d))
    (hx : m.height (x - d) ≤ 0) :
    ∃ S : Finset Site, mag t T o r x ≤ mag t S o r (m.site (x - d) + d) := by
  obtain ⟨R, hR⟩ := (eventually_subset_box (translate (-d) T)).exists
  have hT (y) (hy : y ∈ T) : y + -d ∈ box R := hR (add_mem_translate.mpr hy)
  have hside (y : Site) (hy : y ∈ translate (o + -d) (box r)) : 0 ≤ m.height y := by
    have hy' : y + d ∈ translate o (box r) := by
      rw [mem_translate, show y + d - o = y - (o + -d) by abel]
      exact mem_translate.mp hy
    simpa only [add_sub_cancel_right] using hs _ hy'
  refine ⟨translate d (box R), (translate_mag_le ht (-d) hT o r x).trans ?_⟩
  refine (mag_box_mirror m R ht _ _ hside (x - d) hx).trans ?_
  simpa only [neg_add_cancel_right, add_neg_cancel_right] using
    translate_mag_le ht (T := box R) (S := translate d (box R)) d
      (fun _ hy => add_mem_translate.mpr hy) (o + -d) r (m.site (x - d))

/-- Reorient the half-spaces without changing the reflection. -/
private def reverseMirror (m : LatticeMirror) : LatticeMirror where
  site := m.site
  height x := -m.height x
  invol := m.invol
  height_site x := by rw [m.height_site]
  fixed x hx := m.fixed x (neg_eq_zero.mp hx)
  mem_box := m.mem_box
  edge x i := by
    rcases m.edge x i with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inr ⟨neg_nonpos.mpr h, neg_nonpos.mpr h'⟩
    · exact Or.inl ⟨neg_nonneg.mpr h, neg_nonneg.mpr h'⟩
  weight_invariant := m.weight_invariant

private theorem signed_coordinate_le {o y : Site} {r : ℕ}
    (hy : y ∈ translate o (box r)) (i : Fin 3) {a : ℤ} (ha : a = 1 ∨ a = -1) :
    a * (y i - o i) ≤ r := by
  rw [mem_translate] at hy
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply] at hy
  specialize hy i
  rcases ha with rfl | rfl <;> omega

private theorem signed_cancel {a : ℤ} (ha : a = 1 ∨ a = -1) (l : ℕ) :
    a * (a * (l : ℤ)) = l := by
  rcases ha with rfl | rfl <;> simp

/-- Reflect towards the field through a coordinate plane at distance `l`
from the observation point. The whole field box is on the near side. -/
theorem mirror_coord (t : ℝ) (ht : 0 ≤ t) (T : Finset Site) (o : Site) (r : ℕ)
    (x : Site) (i : Fin 3) (a : ℤ) (ha : a = 1 ∨ a = -1) (l : ℕ)
    (hl : (r : ℤ) + l ≤ a * (x i - o i)) :
    ∃ S : Finset Site, mag t T o r x ≤ mag t S o r (Function.update x i (x i - 2 * a * l)) := by
  obtain ⟨m, hsite, hh⟩ : ∃ m : LatticeMirror, m.site = reflectSite i ∧
      ∀ y, m.height y = -(a * y i) := by
    rcases ha with rfl | rfl
    · exact ⟨reverseMirror (coordinateMirror i), rfl, fun y => by simp [reverseMirror, coordinateMirror]⟩
    · exact ⟨coordinateMirror i, rfl, fun y => by simp [coordinateMirror]⟩
  let d := Function.update x i (x i - a * l)
  have hs (y) (hy : y ∈ translate o (box r)) : 0 ≤ m.height (y - d) := by
    rw [hh, Pi.sub_apply, show d i = x i - a * l from Function.update_self _ _ _]
    linarith only [hl, signed_coordinate_le hy i ha, signed_cancel ha l]
  have hx : m.height (x - d) ≤ 0 := by
    rw [hh, Pi.sub_apply, show d i = x i - a * l from Function.update_self _ _ _,
      sub_sub_cancel, signed_cancel ha]
    omega
  have he : m.site (x - d) + d = Function.update x i (x i - 2 * a * l) := by
    rw [hsite]
    ext k
    by_cases hk : k = i
    · subst k
      simp [reflectSite_apply, d]
      ring
    · simp [reflectSite_apply, d, hk]
  simpa only [he] using translate_mirror m ht T o r x d hs hx

private theorem signed_diagonal (i j : Fin 3) (hij : i ≠ j)
    (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ∃ m : LatticeMirror, (∀ y, m.height y = -(a * y i + b * y j)) ∧
      (∀ y, m.site y i = -a * b * y j) ∧ (∀ y, m.site y j = -a * b * y i) ∧
      ∀ y k, k ≠ i → k ≠ j → m.site y k = y k := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · refine ⟨reverseMirror (negativeDiagonalMirror i j hij), ?_, ?_, ?_, ?_⟩
    all_goals simp [reverseMirror, negativeDiagonalMirror, negativeDiagonalSite_apply i j hij, hij.symm]
    intro y k hki hkj
    simp [hki, hkj]
  · refine ⟨reverseMirror (diagonalMirror i j hij), ?_, ?_, ?_, ?_⟩
    · intro y
      simp [reverseMirror, diagonalMirror, sub_eq_add_neg]
    · simp [reverseMirror, diagonalMirror, diagonalSite]
    · simp [reverseMirror, diagonalMirror, diagonalSite]
    · intro y k hki hkj
      simp [reverseMirror, diagonalMirror, diagonalSite, Equiv.swap_apply_of_ne_of_ne hki hkj]
  · refine ⟨diagonalMirror i j hij, ?_, ?_, ?_, ?_⟩
    · intro y
      simp [diagonalMirror]
      ring
    · simp [diagonalMirror, diagonalSite]
    · simp [diagonalMirror, diagonalSite]
    · intro y k hki hkj
      simp [diagonalMirror, diagonalSite, Equiv.swap_apply_of_ne_of_ne hki hkj]
  · refine ⟨negativeDiagonalMirror i j hij, ?_, ?_, ?_, ?_⟩
    all_goals simp [negativeDiagonalMirror, negativeDiagonalSite_apply i j hij, hij.symm, add_comm]
    intro y k hki hkj
    simp [hki, hkj]

/-- The four signed face-diagonal directions use the two exchange
reflections, each with both orientations. -/
theorem mirror_diag (t : ℝ) (ht : 0 ≤ t) (T : Finset Site) (o : Site) (r : ℕ)
    (x : Site) (i j : Fin 3) (hij : i ≠ j) (a b : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (l : ℕ)
    (hl : 2 * (r : ℤ) + l ≤ a * (x i - o i) + b * (x j - o j)) :
    ∃ S : Finset Site, mag t T o r x ≤ mag t S o r
      (Function.update (Function.update x i (x i - a * l)) j (x j - b * l)) := by
  obtain ⟨m, hh, hi, hj, hk⟩ := signed_diagonal i j hij a b ha hb
  let d := Function.update x i (x i - a * l)
  have hdi : d i = x i - a * l := Function.update_self _ _ _
  have hdj : d j = x j := Function.update_of_ne hij.symm _ _
  have hs (y) (hy : y ∈ translate o (box r)) : 0 ≤ m.height (y - d) := by
    rw [hh, Pi.sub_apply, Pi.sub_apply, hdi, hdj]
    linarith only [hl, signed_coordinate_le hy i ha, signed_coordinate_le hy j hb, signed_cancel ha l]
  have hx : m.height (x - d) ≤ 0 := by
    rw [hh, Pi.sub_apply, Pi.sub_apply, hdi, hdj, sub_sub_cancel, signed_cancel ha, sub_self,
      mul_zero, add_zero]
    omega
  have he : m.site (x - d) + d =
      Function.update (Function.update x i (x i - a * l)) j (x j - b * l) := by
    ext k
    rw [Pi.add_apply]
    by_cases hki : k = i
    · subst k
      simp [hi, hdi, hdj, hij]
    by_cases hkj : k = j
    · subst k
      rw [hj, Pi.sub_apply, hdi, hdj, sub_sub_cancel, Function.update_self]
      linarith only [congrArg (fun z : ℤ => b * z) (signed_cancel ha l)]
    · rw [hk _ _ hki hkj]
      simp [hki, hkj]
  simpa only [he] using translate_mirror m ht T o r x d hs hx

end IsingI.Shell
end
