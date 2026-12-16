module

public import UniqueCFT.Entropy.SweepSample
public import UniqueCFT.Entropy.Half.Tip
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A rotating-line sweep inside a square. The swept sector and the
outer unmeasured region meet only through a pair of angular tips
after excising the middle slit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Half

open Set MeasureTheory Sweep Bornology

def depth (z : ℂ) := -z.im

def chamber (L : ℝ) : Set ℂ :=
  {z | 0 < z.re ∧ z.re < 5 * L ∧ -L < depth z ∧ depth z < 5 * L}

def square (L : ℝ) : Set ℂ :=
  {z | 0 < z.re ∧ z.re < 4 * L ∧ 0 < depth z ∧ depth z < 4 * L}

/-- Sites entering as the slope of the sweeping line goes from -1 to 0. -/
def sector (L : ℝ) := square L ∩ {z | depth z < z.re}

def base (L : ℝ) := square L \ sector L

def rest (L : ℝ) := chamber L \ square L

/-- A rectangle strictly inside the swept sector. -/
def probe (L : ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo (L / 4) (L / 2) ∧ depth z ∈ Ioo (L / 16) (L / 8)}

def line (z : ℂ) := 2 * z.re - depth z

def margin (L : ℝ) (z : ℂ) := min (depth z) (4 * L - depth z)

def upper (L : ℝ) := square L ∩ {z | margin L z ≤ 2 * line z}

def lower (L : ℝ) := square L ∩ {z | margin L z ≤ -2 * line z}

def slit (L : ℝ) := square L \ (upper L ∪ lower L)

variable {L : ℝ} {z : ℂ}

theorem measurable_depth : Measurable depth := Complex.measurable_im.neg

theorem norm_chamber (hz : z ∈ chamber L) : ‖z‖ < 10 * L := by
  obtain ⟨hx,hx',hy,hy'⟩ := hz
  have h : |z.im| < 5 * L := by
    unfold depth at hy hy'
    rw [abs_lt]
    constructor <;> linarith
  exact (Complex.norm_le_abs_re_add_abs_im z).trans_lt
    (by rw [abs_of_pos hx]; linarith only [hx',h])

theorem window_chamber (L : ℝ) : Window (chamber L) := by
  have hx := Complex.measurable_re
  exact ⟨(measurableSet_lt measurable_const hx).inter
    ((measurableSet_lt hx measurable_const).inter
      ((measurableSet_lt measurable_const measurable_depth).inter
        (measurableSet_lt measurable_depth measurable_const))),
    isBounded_iff_forall_norm_le.mpr ⟨10 * L, fun _ hz => (norm_chamber hz).le⟩⟩

theorem square_chamber (L : ℝ) : square L ⊆ chamber L := by
  rintro z ⟨hx,hx',hy,hy'⟩
  exact ⟨hx,by linarith,by linarith,by linarith⟩

theorem window_square (L : ℝ) : Window (square L) := by
  have hx := Complex.measurable_re
  exact ⟨(measurableSet_lt measurable_const hx).inter
    ((measurableSet_lt hx measurable_const).inter
      ((measurableSet_lt measurable_const measurable_depth).inter
        (measurableSet_lt measurable_depth measurable_const))),
    (window_chamber L).bounded.subset (square_chamber L)⟩

theorem window_sector (L : ℝ) : Window (sector L) :=
  ⟨(window_square L).measurable.inter (measurableSet_lt measurable_depth Complex.measurable_re),
    (window_square L).bounded.subset inter_subset_left⟩

theorem window_base (L : ℝ) : Window (base L) := (window_square L).sdiff (window_sector L)

theorem window_rest (L : ℝ) : Window (rest L) := (window_chamber L).sdiff (window_square L)

theorem probe_sector (L : ℝ) : probe L ⊆ sector L := by
  rintro z ⟨⟨hx,hx'⟩,hy,hy'⟩
  exact ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,by change depth z < z.re; linarith⟩

theorem window_probe (L : ℝ) : Window (probe L) :=
  ⟨(Complex.measurable_re measurableSet_Ioo).inter (measurable_depth measurableSet_Ioo),
    (window_sector L).bounded.subset (probe_sector L)⟩

theorem positive_margin (hz : z ∈ square L) : 0 < margin L z :=
  lt_min hz.2.2.1 (sub_pos.mpr hz.2.2.2)

theorem sector_upper (L : ℝ) : sector L ⊆ upper L := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  change margin L z ≤ 2 * line z
  apply (min_le_left _ _).trans
  unfold line
  have ha : depth z < z.re := hz.2
  linarith only [ha,hz.1.1]

theorem upper_lower (L : ℝ) : Disjoint (upper L) (lower L) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨hz,h₁⟩ ⟨_,h₂⟩
  change margin L z ≤ 2 * line z at h₁
  change margin L z ≤ -2 * line z at h₂
  linarith only [positive_margin hz,h₁,h₂]

theorem base_eq (L : ℝ) :
    base L = ((upper L \ sector L) ∪ lower L) ∪ slit L := by
  have hAU := sector_upper L
  have hUL := Set.disjoint_left.mp (upper_lower L)
  have hU : upper L ⊆ square L := inter_subset_left
  have hD : lower L ⊆ square L := inter_subset_left
  unfold base slit
  ext z
  simp only [mem_sdiff, mem_union]
  have h₁ := @hAU z
  have h₂ := @hU z
  have h₃ := @hD z
  have h₄ := @hUL z
  tauto

/-! Two angular tips suffice for both information charges. The first
is the pivot of the sweeping line. The second is where the open slit
reaches the bottom side of the square. -/


def tips (L : ℝ) : Finset ℂ := {0, Complex.mk (2 * L) (-4 * L)}

theorem tips_count (L : ℝ) : (tips L).card ≤ 2 := by
  exact (Finset.card_insert_le _ _).trans (by simp)

variable {w : ℂ}

theorem near_tip (h : z ∈ square L) :
    ∃ t ∈ tips L, ‖z - t‖ ≤ 8 * L ∧
      2 * ‖z - t‖ ≤ |line z| + 3 * margin L z := by
  obtain ⟨hx,hx',hy,hy'⟩ := h
  have hl := le_abs_self (line z)
  have hn := neg_le_abs (line z)
  rcases le_total (depth z) (4 * L - depth z) with h | h
  · refine ⟨0, by simp [tips], ?_⟩
    rw [sub_zero, margin, min_eq_left h]
    have he : |z.im| = depth z := abs_of_neg (neg_pos.mp hy)
    have hu := Complex.norm_le_abs_re_add_abs_im z
    rw [he, abs_of_pos hx] at hu
    unfold line at *
    exact ⟨by linarith only [hu,hx',hy'], by linarith only [hu,hl]⟩
  · let t := Complex.mk (2 * L) (-4 * L)
    refine ⟨t, by simp [t,tips], ?_⟩
    rw [margin,min_eq_right h]
    have hu := Complex.norm_le_abs_re_add_abs_im (z - t)
    have he : (z - t).im = 4 * L - depth z := by
      simp only [Complex.sub_im,t,depth]
      ring
    rw [he,abs_of_pos (sub_pos.mpr hy'),Complex.sub_re] at hu
    change ‖z - t‖ ≤ |z.re - 2 * L| + (4 * L - depth z) at hu
    have hr : |z.re - 2 * L| ≤ 2 * L := abs_le.mpr ⟨by linarith,by linarith⟩
    have hb : |z.re - 2 * L| ≤ (|line z| + (4 * L - depth z)) / 2 := by
      unfold line at *
      rw [abs_le]
      constructor <;> linarith only [hl,hn,hy']
    exact ⟨by linarith only [hu,hr,hy,hy',h], by linarith only [hu,hb]⟩

private theorem coordinate (z w : ℂ) :
    (-‖z - w‖ ≤ z.re - w.re ∧ z.re - w.re ≤ ‖z - w‖) ∧
    (-‖z - w‖ ≤ depth z - depth w ∧ depth z - depth w ≤ ‖z - w‖) := by
  have h := Complex.abs_re_le_norm (z - w)
  have h' := Complex.abs_im_le_norm (z - w)
  rw [Complex.sub_re, abs_le] at h
  rw [Complex.sub_im, abs_le] at h'
  unfold depth
  exact ⟨h, by constructor <;> linarith only [h'.1,h'.2]⟩

theorem upper_far (hz : z ∈ upper L) (hw : w ∉ chamber L ∨ w ∈ lower L) :
    line z ≤ 8 * ‖z - w‖ := by
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := coordinate z w
  obtain ⟨⟨ha,hb,hc,hd⟩,_⟩ := hz
  rcases hw with hw | hw
  · unfold line
    by_contra! he
    exact hw ⟨by linarith,by linarith,by linarith,by linarith⟩
  · have hh := positive_margin hw.1
    have hl : margin L w ≤ -2 * line w := hw.2
    unfold line at *
    linarith only [hh,hl,hx',hy,norm_nonneg (z-w)]

theorem slit_far (hz : z ∈ slit L) (hw : w ∉ square L) :
    margin L z ≤ 4 * ‖z - w‖ := by
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := coordinate z w
  have hp := min_le_left (depth z) (4 * L - depth z)
  have hq := min_le_right (depth z) (4 * L - depth z)
  have ha : 2 * line z < margin L z :=
    lt_of_not_ge fun h => hz.2 (Or.inl ⟨hz.1,h⟩)
  have hb : -2 * line z < margin L z :=
    lt_of_not_ge fun h => hz.2 (Or.inr ⟨hz.1,h⟩)
  by_contra! he
  unfold line margin at ha hb
  unfold margin at he
  have hn := norm_nonneg (z-w)
  exact hw ⟨by linarith,by linarith,by linarith,by linarith⟩

variable {ι : Type*} {p : ι → ℂ} {A B : Finset ι}

theorem upper_tipped (ha : ∀ i ∈ A, p i ∈ upper L)
    (hb : ∀ i ∈ B, p i ∉ chamber L ∨ p i ∈ lower L) :
    Tipped p A B (tips L) L := by
  intro i hi
  have hx := ha i hi
  obtain ⟨t,ht,h₁,h₂⟩ := near_tip hx.1
  have hu : margin L (p i) ≤ 2 * line (p i) := hx.2
  rw [abs_of_pos (by linarith only [hu, positive_margin hx.1] : 0 < line (p i))] at h₂
  refine ⟨t,ht,h₁,fun j hj => ?_⟩
  linarith only [hu,h₂,upper_far hx (hb j hj),norm_nonneg (p i - p j)]

theorem slit_tipped (ha : ∀ i ∈ A, p i ∈ slit L)
    (hb : ∀ i ∈ B, p i ∉ square L) :
    Tipped p A B (tips L) L := by
  intro i hi
  have hx := ha i hi
  obtain ⟨t,ht,h₁,h₂⟩ := near_tip hx.1
  have hu : |line (p i)| ≤ margin L (p i) / 2 := by
    have hp : 2 * line (p i) < margin L (p i) :=
      lt_of_not_ge fun h => hx.2 (Or.inl ⟨hx.1,h⟩)
    have hq : -2 * line (p i) < margin L (p i) :=
      lt_of_not_ge fun h => hx.2 (Or.inr ⟨hx.1,h⟩)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨t,ht,h₁,fun j hj => ?_⟩
  linarith only [hu,h₂,slit_far hx (hb j hj),norm_nonneg (p i - p j)]

end UniqueCFT.Entropy.Half
end
