module

public import IsingI.Wall.Grid
import NonGaussianQFT.Grid.LimitBox
import NonGaussianQFT.Grid.Translate

/-! Cover a finite separating face by squares of side t and singletons
in the boundary strip. Translating an intact free box into the domain
gives a common lower bound on every square. -/

@[expose] public section
noncomputable section
namespace IsingI.Wall

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Filter

/-- One finite box supplies the required lower bound at every displacement
of size at most t. The margin R is fixed before the ambient size N grows. -/
private theorem exists_margin (ν : CriticalState) (t : ℕ) :
    ∃ R : ℕ, ∀ z ∈ box t, axialCorrelation ν (3 * t) / 2 ≤ Grid.G (box R) 0 z := by
  have he : ∀ᶠ R : ℕ in atTop, ∀ z ∈ box t,
      axialCorrelation ν (3 * t) / 2 ≤ Grid.G (box R) 0 z := by
    refine (eventually_all_finset _).mpr fun z hz => ?_
    have hsum : (∑ i, (z i).natAbs) ≤ 3 * t := by
      calc
        _ ≤ ∑ _i : Fin 3, t := Finset.sum_le_sum fun i hi =>
          (Finset.le_sup (f := fun j => (z j).natAbs) hi).trans
            (mem_box_iff_latticeRadius_le.mp hz)
        _ = _ := by simp
    have hq := ν.hasEnergyBound.axial_pos ν.selectionMMS (3 * t)
    have hh : axialCorrelation ν (3 * t) / 2 < spinCorrelation ν (z - 0) := by
      rw [sub_zero]
      exact (half_lt_self hq).trans_le
        ((ν.selectionMMS.antitone hsum).trans (ν.selectionMMS.lower z))
    exact ((Grid.tendsto_G_box ν 0 z).eventually_const_lt hh).mono fun _ h => h.le
  exact he.exists

private abbrev Vertex (N : ℕ) := ↥(box (2 * N))

/-- Shift the coordinate interval [−2N, 2N] to [0, 4N]. -/
private def offset {N : ℕ} (x : Vertex N) (i : Fin 3) : ℕ :=
  (x.val i + ↑(2 * N)).toNat

private theorem offset_spec {N : ℕ} (x : Vertex N) (i : Fin 3) :
    (offset x i : ℤ) = x.val i + ↑(2 * N) ∧ offset x i ≤ 4 * N := by
  have hh := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp x.property i)
  unfold offset
  omega

private def strip (N R : ℕ) : Finset ℕ :=
  Finset.range R ∪ (Finset.range R).image (fun i => 4 * N - i)

private theorem safe_of_not_strip {N R a : ℕ} (ha : a ≤ 4 * N) (h : a ∉ strip N R) :
    R ≤ a ∧ a + R ≤ 4 * N := by
  rw [strip, Finset.mem_union, not_or] at h
  refine ⟨le_of_not_gt (mt Finset.mem_range.mpr h.1), ?_⟩
  by_contra! hsmall
  exact h.2 (Finset.mem_image.mpr ⟨4 * N - a, Finset.mem_range.mpr (by omega), by omega⟩)

private def rim (N R : ℕ) : Finset (ℕ × ℕ) :=
  (strip N R ×ˢ Finset.range (4 * N + 1)) ∪ (Finset.range (4 * N + 1) ×ˢ strip N R)

private theorem rim_card (N R : ℕ) : (rim N R).card ≤ 4 * R * (4 * N + 1) := by
  have hstrip : (strip N R).card ≤ 2 * R := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_range, two_mul]
    exact Nat.add_le_add_left (Finset.card_image_le.trans_eq (Finset.card_range R)) _
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_product, Finset.card_product, Finset.card_range]
  calc
    _ ≤ 2 * R * (4 * N + 1) + (4 * N + 1) * (2 * R) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hstrip) (Nat.mul_le_mul_left _ hstrip)
    _ = _ := by ring

private abbrev Label := (ℕ × ℕ) ⊕ (ℕ × ℕ)

private def labels (N R t : ℕ) : Finset Label :=
  ((Finset.range (4*N/t + 1)) ×ˢ Finset.range (4*N/t + 1)).disjSum (rim N R)

private theorem labels_card {N R t : ℕ} (ht : 0 < t) (htN : t ≤ N) (hN : R * t^2 ≤ N) :
    (labels N R t).card * t^2 ≤ 200 * N^2 := by
  have hN₀ : 0 < N := ht.trans_le htN
  have hside : (4*N/t + 1) * t ≤ 5 * N := by
    rw [add_mul, one_mul]
    have := Nat.div_mul_le_self (4 * N) t
    omega
  have hs : 4 * N + 1 ≤ 5 * N := by omega
  unfold labels
  rw [Finset.card_disjSum, Finset.card_product, Finset.card_range, add_mul,
    ← sq, ← mul_pow]
  calc
    _ ≤ (5 * N)^2 + 4 * R * (4 * N + 1) * t^2 :=
      Nat.add_le_add (Nat.pow_le_pow_left hside _) (Nat.mul_le_mul_right _ (rim_card N R))
    _ = (5 * N)^2 + 4 * (R * t^2) * (4 * N + 1) := by ring
    _ ≤ (5 * N)^2 + 4 * N * (5 * N) := by gcongr
    _ ≤ _ := by nlinarith

private def part (N R t n : ℕ) : Label → Set (Vertex N)
  | .inl k => {x | x.val 0 = (n : ℤ) ∧ (offset x 1, offset x 2) ∉ rim N R ∧
      (offset x 1 / t, offset x 2 / t) = k}
  | .inr k => {x | x.val 0 = (n : ℤ) ∧ (offset x 1, offset x 2) = k}

private theorem part_cover {N n : ℕ} (R t : ℕ) (x : Vertex N) (hx : x.val 0 = (n : ℤ)) :
    ∃ i ∈ labels N R t, x ∈ part N R t n i := by
  by_cases he : (offset x 1, offset x 2) ∈ rim N R
  · exact ⟨.inr _, Finset.inr_mem_disjSum.mpr he, hx, rfl⟩
  · refine ⟨.inl (offset x 1 / t, offset x 2 / t),
      Finset.inl_mem_disjSum.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩), hx, he, rfl⟩
    · exact Finset.mem_range_succ_iff.mpr (Nat.div_le_div_right (offset_spec x 1).2)
    · exact Finset.mem_range_succ_iff.mpr (Nat.div_le_div_right (offset_spec x 2).2)

/-- Every non-rim point admits translation of the common margin box. -/
private theorem margin_subset {N n R : ℕ} (hn : n ≤ N) (hR : R ≤ N)
    {x : Vertex N} (hx : x.val 0 = (n : ℤ)) (hrim : (offset x 1, offset x 2) ∉ rim N R) :
    Grid.translate x.val (box R) ⊆ box (2 * N) := by
  have hmid (i : Fin 3) : R ≤ offset x i ∧ offset x i + R ≤ 4 * N := by
    fin_cases i
    · change R ≤ offset x 0 ∧ offset x 0 + R ≤ 4 * N
      have hh := (offset_spec x 0).1
      omega
    · exact safe_of_not_strip (offset_spec x 1).2 fun h =>
        hrim (Finset.mem_union.mpr (Or.inl (Finset.mem_product.mpr
          ⟨h, Finset.mem_range_succ_iff.mpr (offset_spec x 2).2⟩)))
    · exact safe_of_not_strip (offset_spec x 2).2 fun h =>
        hrim (Finset.mem_union.mpr (Or.inr (Finset.mem_product.mpr
          ⟨Finset.mem_range_succ_iff.mpr (offset_spec x 1).2, h⟩)))
  intro z hz
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have hz' := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Grid.mem_translate.mp hz) i)
  rw [Pi.sub_apply] at hz'
  have he := (offset_spec x i).1
  have hsafe := hmid i
  omega

private theorem same_piece_displacement {N t : ℕ} (ht : 0 < t) {x y : Vertex N}
    (h0 : x.val 0 = y.val 0)
    (h : (offset x 1 / t, offset x 2 / t) = (offset y 1 / t, offset y 2 / t)) :
    y.val - x.val ∈ box t := by
  have hcoord (i : Fin 3) (hi : offset x i / t = offset y i / t) :
      -(t : ℤ) ≤ (y.val - x.val) i ∧ (y.val - x.val) i ≤ (t : ℤ) := by
    have hx₁ := Nat.div_mul_le_self (offset x i) t
    have hx₂ := Nat.lt_div_mul_add (a := offset x i) ht
    rw [hi] at hx₁ hx₂
    have hy₁ := Nat.div_mul_le_self (offset y i) t
    have hy₂ := Nat.lt_div_mul_add (a := offset y i) ht
    have hx := (offset_spec x i).1
    have hy := (offset_spec y i).1
    rw [Pi.sub_apply]
    omega
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  fin_cases i
  · simp [h0]
  · exact hcoord 1 (congrArg Prod.fst h)
  · exact hcoord 2 (congrArg Prod.snd h)

private theorem singleton_eq {N : ℕ} {x y : Vertex N}
    (h0 : x.val 0 = y.val 0)
    (h : (offset x 1, offset x 2) = (offset y 1, offset y 2)) : x = y := by
  have hcoord (i : Fin 3) (hi : offset x i = offset y i) : x.val i = y.val i := by
    have hx := (offset_spec x i).1
    have hy := (offset_spec y i).1
    omega
  apply Subtype.ext
  funext i
  fin_cases i
  · exact h0
  · exact hcoord 1 (congrArg Prod.fst h)
  · exact hcoord 2 (congrArg Prod.snd h)

private theorem part_correlation (ν : CriticalState) {N n R t : ℕ} (ht : 0 < t)
    (hn : n ≤ N) (hR : R ≤ N)
    (hmargin : ∀ z ∈ box t, axialCorrelation ν (3 * t) / 2 ≤ Grid.G (box R) 0 z)
    (i : Label) (x : Vertex N) (hx : x ∈ part N R t n i)
    (y : Vertex N) (hy : y ∈ part N R t n i) :
    axialCorrelation ν (3*t) / 2 ≤ DSS.correlation (J (box (2*N))) 0 x y := by
  cases i with
  | inl k =>
    obtain ⟨hx0, he, hxk⟩ := hx
    obtain ⟨hy0, _, hyk⟩ := hy
    have hd := same_piece_displacement ht (x := x) (y := y)
      (hx0.trans hy0.symm) (hxk.trans hyk.symm)
    rw [correlation_eq]
    refine le_trans ?_ (Grid.G_mono (margin_subset hn hR (x := x) hx0 he) x.val y.val)
    rw [Grid.G_translate_sub, sub_self]
    exact hmargin _ hd
  | inr k =>
    obtain ⟨hx0, hxk⟩ := hx
    obtain ⟨hy0, hyk⟩ := hy
    have hxy := singleton_eq (x := x) (y := y) (hx0.trans hy0.symm) (hxk.trans hyk.symm)
    have hq : axialCorrelation ν (3 * t) ≤ 1 := by
      simpa [axialCorrelation] using ν.selectionMMS.antitone (Nat.zero_le (3 * t))
    rw [hxy]
    simp only [DSS.correlation, DSS.sgn_sq, DSS.average_const]
    linarith

/-- A single separating plane in a free box admits a quadratic number
of patches, in units of t. The fixed-width edge strip contributes only
linearly many singletons, where the zero-field correlation is one. -/
theorem eventually_patch (ν : CriticalState) (n t : ℕ) (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, ∃ (m : ℕ) (patch : Fin m → Set ↥(box (2*N))),
      (m : ℝ) * (t : ℝ)^2 ≤ 200 * (N : ℝ)^2 ∧
      {x : ↥(box (2*N)) | x.val 0 = (n : ℤ)} ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin m)), patch i ∧
      ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ x ∈ patch i, ∀ y ∈ patch i,
        axialCorrelation ν (3*t) / 2 ≤ DSS.correlation (J (box (2*N))) 0 x y := by
  obtain ⟨R, hmargin⟩ := exists_margin ν t
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop t, eventually_ge_atTop R,
    eventually_ge_atTop (R * t^2)] with N hn htN hR hN
  let S := labels N R t
  let patch (i : Fin S.card) := part N R t n (S.equivFin.symm i).val
  refine ⟨S.card, patch, ?_, ?_, fun i _ => part_correlation ν ht hn hR hmargin _⟩
  · exact_mod_cast labels_card ht htN hN
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := part_cover R t x (n := n) hx
    refine Set.mem_iUnion₂.mpr ⟨S.equivFin ⟨i, hi⟩, Finset.mem_univ _, ?_⟩
    simpa only [patch, Equiv.symm_apply_apply] using hxi

end IsingI.Wall
end
