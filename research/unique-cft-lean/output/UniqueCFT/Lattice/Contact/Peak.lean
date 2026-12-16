module

public import IsingI.Harnack.Cut
import NonzeroQFT.AtlasUpperCubeGeometry

/-! A weighted maximum on the integer lattice converts oscillation control
on each parity class into a mean value bound on the even sublattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack

/-- All three coordinates are even, independent of the center of the box. -/
def evenCube (o : Site) (r : ℕ) : Finset Site :=
  (translate o (box r)).filter fun z => ∀ i, z i % 2 = 0

/-- Move through the parity class of the base point in steps of length two. -/
def stride (z u : Site) : Site := fun i => z i + 2 * u i

/-- The corresponding point on the even sublattice. -/
def evenStride (z u : Site) : Site := fun i => stride z u i - z i % 2

variable {o x z u : Site} {r s D : ℕ} {f : Site → ℝ}

theorem stride_radius (hu : u ∈ box r) : latticeRadius (stride z u - z) ≤ 2 * r := by
  apply Finset.sup_le
  intro i _
  have h := (coord_bound u i).trans (mem_box_iff_latticeRadius_le.mp hu)
  simp only [Pi.sub_apply, stride]
  omega

theorem evenStride_close (z u : Site) :
    latticeRadius (evenStride z u - stride z u) ≤ 1 := by
  apply Finset.sup_le
  intro i _
  simp only [Pi.sub_apply, evenStride]
  omega

theorem evenStride_injective (z : Site) : Function.Injective (evenStride z) := by
  intro u v h
  funext i
  have hi := congrFun h i
  simp only [evenStride, stride] at hi
  omega

theorem evenStride_mem (hs : 0 < s) (hz : latticeRadius (stride z u - o) ≤ 2 * s) :
    evenStride z u ∈ evenCube o (3 * s) := by
  refine Finset.mem_filter.mpr ⟨mem_cube.mpr ?_, ?_⟩
  · have ht := radius_triangle (evenStride z u) (stride z u) o
    have h := evenStride_close z u
    omega
  · intro i
    simp only [evenStride, stride]
    omega

/-- The cubic weight matches the volume of the averaging region. We allow
radius zero, so no minimum size of the initial cube is needed. -/
theorem exists_volume_peak (hD : 0 < D) (hx : latticeRadius (x - o) ≤ s)
    (hf : ∀ i, 0 ≤ f i) :
    ∃ (z : Site) (r : ℕ), latticeRadius (z - o) ≤ 2 * s ∧ D * r ≤ s ∧
      (s : ℝ)^3 * f x ≤ (2 * (D : ℝ))^3 * ((box r).card : ℝ) * f z ∧
      ∀ y, latticeRadius (y - z) ≤ D * r → latticeRadius (y - o) ≤ 2 * s ∧ f y ≤ 8 * f z := by
  let d (i : Site) := 2 * s + 1 - latticeRadius (i - o)
  let U := translate o (box (2 * s))
  have hxU : x ∈ U := mem_cube.mpr (by omega)
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image U (fun i => (d i : ℝ)^3 * f i) ⟨x, hxU⟩
  have hz' := mem_cube.mp hz
  have hd : 0 < d z := by unfold d; omega
  let r := d z / (2 * D)
  have hr : 2 * (D * r) ≤ d z := by rw [← mul_assoc]; exact Nat.mul_div_le _ _
  have hdr : d z ≤ 2 * s + 1 := Nat.sub_le _ _
  refine ⟨z, r, hz', by omega, ?_, ?_⟩
  · have hxd : (s : ℝ) ≤ d x := Nat.cast_le.mpr (by unfold d; omega)
    have hzd : (d z : ℝ) ≤ 2 * (D : ℝ) * (2 * (r : ℝ) + 1) := by
      have h := Nat.lt_mul_div_succ (d z) (show 0 < 2 * D by omega)
      exact_mod_cast h.le.trans (Nat.mul_le_mul_left (2 * D)
        (show r + 1 ≤ 2 * r + 1 by omega))
    rw [box_card_cast, ← mul_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hxd 3) (hf x)).trans
      ((hmax x hxU).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hzd 3) (hf z)))
  · intro y hy
    have ht := radius_triangle y z o
    have hy' : latticeRadius (y - o) ≤ 2 * s := by unfold d at hr; omega
    have hyd : (d z : ℝ) ≤ 2 * (d y : ℝ) := by
      have h : d z ≤ 2 * d y := by unfold d at hr ⊢; omega
      exact_mod_cast h
    refine ⟨hy', ?_⟩
    have hdp : 0 < (d z : ℝ) := Nat.cast_pos.mpr hd
    apply (mul_le_mul_iff_right₀ (pow_pos hdp 3)).mp
    have h₁ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hyd 3) (hf y)
    linarith only [h₁, hmax y (mem_cube.mpr hy')]

/-- A peak cannot lose half of its height along the doubled grid if its
larger neighborhood is bounded by eight times its central value. -/
def PeakPersistence (f : Site → ℝ) (o : Site) (s D : ℕ) : Prop :=
  ∀ z, latticeRadius (z - o) ≤ 2 * s → ∀ r : ℕ, 0 < r → D * r ≤ s →
    (∀ y, latticeRadius (y - z) ≤ D * r → f y ≤ 8 * f z) →
    ∀ u ∈ box r, f z ≤ 2 * f (stride z u)

/-- A fixed local comparison permits shifting each parity class to the
even sublattice at bounded cost. -/
def NeighborComparison (f : Site → ℝ) (o : Site) (s : ℕ) (C : ℝ) : Prop :=
  ∀ y, latticeRadius (y - o) ≤ 2 * s → ∀ w, latticeRadius (w - y) ≤ 1 → f y ≤ C * f w

/-- An explicit local mean value inequality for the even sublattice. -/
theorem volume_bound {C : ℝ} (hs : 0 < s) (hD : 2 ≤ D) (hC : 0 ≤ C)
    (hf : ∀ i, 0 ≤ f i) (hp : PeakPersistence f o s D)
    (hn : NeighborComparison f o s C) (hx : latticeRadius (x - o) ≤ s) :
    (s : ℝ)^3 * f x ≤ (2 * (D : ℝ))^3 * (2 * C) *
      ∑ y ∈ evenCube o (3 * s), f y := by
  obtain ⟨z, r, hz, hr, hpeak, hlocal⟩ := exists_volume_peak (D := D) (by omega) hx hf
  have hnear (u : Site) (hu : u ∈ box r) : latticeRadius (stride z u - o) ≤ 2 * s :=
    (hlocal _ ((stride_radius hu).trans (Nat.mul_le_mul_right r hD))).1
  have hbound (u : Site) (hu : u ∈ box r) : f z ≤ 2 * C * f (evenStride z u) := by
    have hhalf : f z ≤ 2 * f (stride z u) := by
      by_cases hr' : 0 < r
      · exact hp z hz r hr' hr (fun y h => (hlocal y h).2) u hu
      · have he := latticeRadius_eq_zero.mp ((mem_box_iff_latticeRadius_le.mp hu).trans
          (Nat.eq_zero_of_not_pos hr').le |>.antisymm (Nat.zero_le _))
        have hu' : stride z u = z := by ext i; simp [stride, he]
        rw [hu']
        linarith [hf z]
    rw [mul_assoc]
    exact hhalf.trans (mul_le_mul_of_nonneg_left
      (hn _ (hnear u hu) _ (evenStride_close z u)) (by norm_num))
  apply hpeak.trans
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = ∑ _u ∈ box r, f z := by simp
    _ ≤ ∑ u ∈ box r, 2 * C * f (evenStride z u) := Finset.sum_le_sum hbound
    _ = 2 * C * ∑ y ∈ (box r).image (evenStride z), f y := by
      rw [Finset.sum_image (evenStride_injective z).injOn, Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hf y)
      intro y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
      exact evenStride_mem hs (hnear u hu)

end UniqueCFT.Contact
end
