module

public import NonzeroQFT.AngularOrderingMargin

/-! Real suffix centers and their clearance for the ordered-product estimate (A39). -/

@[expose] public section
noncomputable section

namespace NonzeroQFT.OrderedProductSuffix

open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter
open scoped Topology

/-- Real displacement along the time coordinate of the native frame. -/
def realTimeShift (t : ℝ) : Fin 3 → ℝ := Pi.single 0 t

@[simp] theorem realTimeShift_zero (t : ℝ) : realTimeShift t 0 = t := by
  simp [realTimeShift]

theorem realTimeShift_eq_smul (t : ℝ) : realTimeShift t = t • (Pi.single 0 1 : Fin 3 → ℝ) := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp
  · simp [realTimeShift, Pi.single_eq_of_ne hi]

/-- The suffix at `j` consists of all points with index at least `j`. -/
def tailSize {n : ℕ} (j : Fin (n + 2)) : ℕ := n + 1 - j.val

@[simp] theorem tailSize_zero (n : ℕ) : tailSize (0 : Fin (n + 2)) = n + 1 := rfl

@[simp] theorem tailSize_last (n : ℕ) : tailSize (Fin.last (n + 1)) = 0 := by
  simp [tailSize]

theorem tailSize_castSucc {n : ℕ} (j : Fin (n + 1)) :
    tailSize j.castSucc = tailSize j.succ + 1 := by
  have hj := j.isLt
  simp only [tailSize, Fin.val_castSucc, Fin.val_succ]
  omega

/-- The index of a suffix point in the original configuration. -/
def tailIndex {n : ℕ} (j : Fin (n + 2)) (a : Fin (tailSize j)) : Fin (n + 1) :=
  ⟨j.val + a.val, by have ha := a.isLt; unfold tailSize at ha; omega⟩

/-- The original coordinates of the origin used by a suffix. -/
def suffixOrigin {n : ℕ} (x : Fin (n + 1) → Fin 3 → ℝ) (t : ℝ) :
    Fin (n + 2) → Fin 3 → ℝ :=
  Fin.cases 0 (fun j => x j + realTimeShift (t / 2))

/-- At positive index the suffix is based at the preceding point plus the half delay. -/
def suffix {n : ℕ} (x : Fin (n + 1) → Fin 3 → ℝ) (t : ℝ) (j : Fin (n + 2))
    (a : Fin (tailSize j)) : Fin 3 → ℝ :=
  x (tailIndex j a) - suffixOrigin x t j

@[simp] theorem suffix_zero {n : ℕ} (x : Fin (n + 1) → Fin 3 → ℝ) (t : ℝ) :
    suffix x t 0 = x := by
  funext a
  have ha : tailIndex 0 a = a := Fin.ext (Nat.zero_add _)
  simp [suffix, ha, suffixOrigin]

theorem suffix_succ {n : ℕ} (x : Fin (n + 1) → Fin 3 → ℝ) (t : ℝ) (j : Fin (n + 1))
    (a : Fin (tailSize j.succ)) :
    suffix x t j.succ a = x (tailIndex j.succ a) - x j - realTimeShift (t / 2) := by
  simp only [suffix, suffixOrigin, Fin.cases_succ, sub_sub]

/-- The displacement remaining before each centered insertion. -/
def link {n : ℕ} (x : Fin (n + 1) → Fin 3 → ℝ) (t : ℝ) (j : Fin (n + 1)) : Fin 3 → ℝ :=
  x j - suffixOrigin x t j.castSucc - realTimeShift (t / 2)

@[simp] theorem link_zero {n : ℕ} (x : Fin (n + 1) → Fin 3 → ℝ) (t : ℝ) :
    link x t 0 = x 0 - realTimeShift (t / 2) := by
  simp [link, suffixOrigin, Fin.castSucc_zero]

theorem link_succ {n : ℕ} (x : Fin (n + 1) → Fin 3 → ℝ) (t : ℝ) (j : Fin n) :
    link x t j.succ = x j.succ - x j.castSucc - realTimeShift t := by
  funext i
  simp only [link, Fin.castSucc_succ, suffixOrigin, Fin.cases_succ, Pi.sub_apply, Pi.add_apply]
  by_cases hi : i = 0
  · subst i
    simp only [realTimeShift_zero]
    ring
  · simp [realTimeShift, Pi.single_eq_of_ne hi]

/-- Insert the midpoint and displace the child configuration by the full delay. -/
def prefixedSuffix {n : ℕ} (x : Fin (n + 1) → Fin 3 → ℝ) (t : ℝ) (j : Fin (n + 1)) :
    Fin (tailSize j.succ + 1) → Fin 3 → ℝ :=
  Fin.cons (realTimeShift (t / 2)) (fun a => suffix x t j.succ a + realTimeShift t)

/-- Each parent is the prefixed child shifted by the real link at that step. -/
theorem suffix_step {n : ℕ} (x : Fin (n + 1) → Fin 3 → ℝ) (t : ℝ) (j : Fin (n + 1)) :
    (fun a : Fin (tailSize j.succ + 1) =>
      suffix x t j.castSucc (Fin.cast (tailSize_castSucc j).symm a)) =
      fun a => prefixedSuffix x t j a + link x t j := by
  funext a i
  refine Fin.cases ?_ (fun b => ?_) a
  · have hindex : tailIndex j.castSucc (Fin.cast (tailSize_castSucc j).symm 0) = j := by
      apply Fin.ext
      simp [tailIndex]
    simp only [suffix, hindex, prefixedSuffix, Fin.cons_zero, link, Pi.add_apply, Pi.sub_apply]
    ring
  · have hindex : tailIndex j.castSucc (Fin.cast (tailSize_castSucc j).symm b.succ) =
        tailIndex j.succ b := by
      apply Fin.ext
      simp only [tailIndex, Fin.val_castSucc, Fin.val_cast, Fin.val_succ]
      omega
    simp only [suffix, hindex, prefixedSuffix, Fin.cons_succ, link, suffixOrigin, Fin.cases_succ,
      Pi.add_apply, Pi.sub_apply]
    by_cases hi : i = 0
    · subst i
      simp only [realTimeShift_zero]
      ring
    · simp only [realTimeShift, Pi.single_eq_of_ne hi]
      ring

/-- A common clearance for the midpoint, the first link, and every later link. -/
structure HasClearance {n : ℕ} (x : Fin (n + 1) → Fin 3 → ℝ) (t δ : ℝ) : Prop where
  positive : 0 < δ
  delay : δ ≤ t / 2
  initial : t / 2 + δ ≤ x 0 0
  gap : ∀ j : Fin n, t + δ ≤ x j.succ 0 - x j.castSucc 0

private theorem time_monotone {n : ℕ} {x : Fin (n + 1) → Fin 3 → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hgap : ∀ j : Fin n, s ≤ x j.succ 0 - x j.castSucc 0) :
    Monotone (fun j => x j 0) :=
  Fin.monotone_iff_le_succ.mpr fun j => sub_nonneg.mp (hs.trans (hgap j))

private theorem time_gap_le_of_lt {n : ℕ} {x : Fin (n + 1) → Fin 3 → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hgap : ∀ j : Fin n, s ≤ x j.succ 0 - x j.castSucc 0)
    {a b : Fin (n + 1)} (hab : a < b) : s ≤ x b 0 - x a 0 := by
  have hb : b ≠ 0 := ne_of_gt ((Fin.zero_le a).trans_lt hab)
  obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hb
  have hpre : a ≤ j.castSucc := by
    simp only [Fin.le_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hab ⊢
    omega
  linarith only [time_monotone hs hgap hpre, hgap j]

namespace HasClearance

variable {n : ℕ} {x : Fin (n + 1) → Fin 3 → ℝ} {t δ : ℝ}

/-- The link before each insertion is a strict forward translation. -/
theorem link (h : HasClearance x t δ) (j : Fin (n + 1)) :
    δ ≤ OrderedProductSuffix.link x t j 0 := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [link_zero, Pi.sub_apply, realTimeShift_zero]
    linarith only [h.initial]
  · simp only [link_succ, Pi.sub_apply, realTimeShift_zero]
    linarith only [h.gap k]

/-- Every suffix has uniform clearance from time zero and between its centers. -/
theorem suffix (h : HasClearance x t δ) (j : Fin (n + 2)) :
    AngularClusterMargin 0 δ (OrderedProductSuffix.suffix x t j) := by
  have hs : 0 ≤ t + δ := by linarith only [h.positive, h.delay]
  have hpair {a b : Fin (n + 1)} (hab : a < b) := time_gap_le_of_lt hs h.gap hab
  constructor
  · refine Fin.cases (motive := fun j => ∀ a, δ ≤ OrderedProductSuffix.suffix x t j a 0)
      ?_ (fun k a => ?_) j
    · intro a
      rw [suffix_zero]
      have hle : x 0 0 ≤ x a 0 :=
        time_monotone hs h.gap (Fin.zero_le (n := n + 1) a)
      linarith only [hle, h.initial, h.delay, h.positive]
    · have hk : k < tailIndex k.succ a := by
        simp only [tailIndex, Fin.lt_def, Fin.val_succ]
        omega
      simp only [suffix_succ, Pi.sub_apply, realTimeShift_zero]
      linarith only [hpair hk, h.delay, h.positive]
  · intro a b hab
    have hab' : tailIndex j a < tailIndex j b := by
      exact Nat.add_lt_add_left (Fin.lt_def.mp hab) j.val
    simp only [OrderedProductSuffix.suffix, Pi.sub_apply]
    linarith only [hpair hab', h.delay, h.positive]

/-- The centered insertion and the delayed child have the same clearance. -/
theorem prefixedSuffix (h : HasClearance x t δ) (j : Fin (n + 1)) :
    AngularClusterMargin 0 δ (OrderedProductSuffix.prefixedSuffix x t j) := by
  have hchild := h.suffix j.succ
  constructor
  · intro a
    refine Fin.cases ?_ (fun b => ?_) a
    · simpa only [OrderedProductSuffix.prefixedSuffix, Fin.cons_zero, realTimeShift_zero] using h.delay
    · simp only [OrderedProductSuffix.prefixedSuffix, Fin.cons_succ, Pi.add_apply, realTimeShift_zero]
      linarith only [hchild.1 b, h.delay, h.positive]
  · intro a b
    refine Fin.cases ?_ (fun a => ?_) a
    · refine Fin.cases (fun hab => (lt_irrefl _ hab).elim) (fun b _ => ?_) b
      simp only [OrderedProductSuffix.prefixedSuffix, Fin.cons_zero, Fin.cons_succ, Pi.add_apply,
        realTimeShift_zero]
      linarith only [hchild.1 b, h.delay, h.positive]
    · refine Fin.cases (fun hab => (Fin.not_lt_zero _ hab).elim) (fun b hab => ?_) b
      simpa only [OrderedProductSuffix.prefixedSuffix, Fin.cons_succ, Pi.add_apply, realTimeShift_zero,
        add_sub_add_right_eq_sub] using hchild.2 a b (Fin.succ_lt_succ_iff.mp hab)

theorem suffix_positive (h : HasClearance x t δ) (j : Fin (n + 2)) (a : Fin (tailSize j)) :
    0 < OrderedProductSuffix.suffix x t j a 0 :=
  h.positive.trans_le ((h.suffix j).1 a)

theorem suffix_injective (h : HasClearance x t δ) (j : Fin (n + 2)) :
    Function.Injective (OrderedProductSuffix.suffix x t j) :=
  fun _ _ he => ((h.suffix j).strictMono h.positive).injective (congrFun he 0)

theorem prefixedSuffix_positive (h : HasClearance x t δ) (j : Fin (n + 1))
    (a : Fin (tailSize j.succ + 1)) : 0 < OrderedProductSuffix.prefixedSuffix x t j a 0 :=
  h.positive.trans_le ((h.prefixedSuffix j).1 a)

theorem prefixedSuffix_injective (h : HasClearance x t δ) (j : Fin (n + 1)) :
    Function.Injective (OrderedProductSuffix.prefixedSuffix x t j) :=
  fun _ _ he => ((h.prefixedSuffix j).strictMono h.positive).injective (congrFun he 0)

end HasClearance

/-- A sufficiently small real cube preserves the ordered suffix construction with a common
positive clearance. -/
theorem exists_uniformClearance {n : ℕ} {x : Fin (n + 1) → Fin 3 → ℝ} {t : ℝ}
    (ht : 0 < t) (h₀ : t / 2 < x 0 0)
    (hgap : ∀ j : Fin n, t < x j.succ 0 - x j.castSucc 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : Fin (n + 1) → Fin 3 → ℝ,
      (∀ j k, |y j k - x j k| < δ) → HasClearance y t δ := by
  have hfirst : ∀ᶠ δ : ℝ in 𝓝 0, δ < (x 0 0 - t / 2) / 2 :=
    eventually_lt_nhds (half_pos (sub_pos.mpr h₀))
  have hnext : ∀ᶠ δ : ℝ in 𝓝 0, ∀ j : Fin n,
      δ < (x j.succ 0 - x j.castSucc 0 - t) / 3 :=
    eventually_all.mpr fun j => eventually_lt_nhds (div_pos (sub_pos.mpr (hgap j)) (by norm_num))
  have hsmall := (eventually_lt_nhds (half_pos ht)).and (hfirst.and hnext)
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδt, hδ₀, hδgap⟩ := (hpos.and (hsmall.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ, hδ, fun y hy => ⟨hδ, hδt.le, ?_, fun j => ?_⟩⟩
  · linarith only [hδ₀, (abs_lt.mp (hy 0 0)).1]
  · linarith only [hδgap j, (abs_lt.mp (hy j.succ 0)).1, (abs_lt.mp (hy j.castSucc 0)).2]

end NonzeroQFT.OrderedProductSuffix
