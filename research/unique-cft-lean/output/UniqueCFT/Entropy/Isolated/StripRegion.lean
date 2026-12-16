module

public import UniqueCFT.Entropy.Isolated.Window
public import UniqueCFT.Entropy.Pressure.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Common frames for the translates of a shallow strip. At each step
the lower rectangle is unchanged and the shallow history grows by one
period. A single square above the far edge covers all translated tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated.Strip

open Geometry.Pulse Pressure Set Metric

def past (x d e : ℝ) := below 0 ∪ atX x (prior d e)

def total (x d e R : ℝ) := past x d e ∪ above (2*R)

def box (x K W : ℝ) : Set ℂ :=
  {z | x-K < z.re ∧ z.re < x+W+K ∧ -K < z.im}

def stage (x d e K W u : ℝ) : Set ℂ :=
  box x K W ∩ past (x+u) d e

def far (x R K W : ℝ) : Set ℂ :=
  (fun z : ℂ => -z) ⁻¹' window (2*R) (K-x) (W+2*K)

variable {x d e R K W L u v m : ℝ} {z : ℂ}

theorem mem_past :
    z ∈ past x d e ↔ z.im < 0 ∨ z.re-x < -d ∧ 0 < z.im ∧ z.im < e :=
  or_congr Iff.rfl atX_prior

theorem mem_far :
    z ∈ far x R K W ↔ x-K < z.re ∧ z.re < x+W+K ∧ 2*R < z.im ∧ z.im < 2*R+(W+2*K) := by
  simp only [far,mem_preimage,window,mem_ofPred_eq,Complex.neg_im,Complex.neg_re]
  constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem open_past (x d e : ℝ) : IsOpen (past x d e) := by
  apply (open_below _).union
  apply atX_open
  exact (isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

theorem open_total (x d e R : ℝ) : IsOpen (total x d e R) :=
  (open_past _ _ _).union (open_above _)

theorem open_stage (x d e K W u : ℝ) : IsOpen (stage x d e K W u) :=
  ((isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im))).inter (open_past _ _ _)

theorem open_far (x R K W : ℝ) : IsOpen (far x R K W) :=
  (open_window _ _ _).preimage continuous_neg

theorem bounded_far (x R K W : ℝ) : Bornology.IsBounded (far x R K W) :=
  isometry_neg.antilipschitzWith.isBounded_preimage (bounded_window _ _ _)

theorem past_low (he : 0 < e) (hz : z ∈ past x d e) : z.im < e := by
  rcases mem_past.mp hz with h | h
  · exact h.trans he
  · exact h.2.2

theorem bounded_stage (x d K W u : ℝ) (he : 0 < e) :
    Bornology.IsBounded (stage x d e K W u) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨max (-(x-K)) (x+W+K) + max K e,?_⟩
  rintro z ⟨⟨a,b,c⟩,h⟩
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  exact add_le_add (abs_le.mpr ⟨(neg_le.mpr (le_max_left _ _)).trans a.le,
    b.le.trans (le_max_right _ _)⟩) (abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans c.le,
      (past_low he h).le.trans (le_max_right _ _)⟩)

theorem stage_mono (hu : u ≤ v) : stage x d e K W u ⊆ stage x d e K W v := by
  rintro z ⟨h,hz⟩
  refine ⟨h,mem_past.mpr ?_⟩
  rcases mem_past.mp hz with h | ⟨a,b,c⟩
  · exact Or.inl h
  · exact Or.inr ⟨by linarith,b,c⟩

theorem stage_far (he : 0 < e) (hr : e < R) :
    Disjoint (stage x d e K W u) (far x R K W) := by
  apply disjoint_left.mpr
  intro z hz hw
  linarith only [he,hr,past_low he hz.2,(mem_far.mp hw).2.2.1]

theorem stage_slice (hm : 0 < m) (hd : m ≤ d) :
    Disjoint (stage x d e K W u) (atX (x+u) (slice L m d e)) := by
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨h₁,_,h₂,_⟩ := atX_slice.mp hw
  rcases mem_past.mp hz.2 with h | h
  · linarith
  · linarith only [h.1,h₁,hd,hm]

theorem slice_next (hm : 0 < m) (hd : m ≤ d) (hk : 0 < K) (hu : 0 ≤ u)
    (hw : u+L ≤ W) :
    atX (x+u) (slice L m d e) ⊆ stage x d e K W (u+L) := by
  intro z hz
  obtain ⟨h₁,h₂,h₃,h₄⟩ := atX_slice.mp hz
  exact ⟨⟨by linarith,by linarith,by linarith⟩,mem_past.mpr
    (Or.inr ⟨by linarith,h₃,h₄⟩)⟩

theorem move_slice (x u L m d e : ℝ) :
    atX u (atX x (slice L m d e)) = atX (x+u) (slice L m d e) := by
  ext z
  change z - (u:ℂ) - (x:ℂ) ∈ slice L m d e ↔ _
  rw [← sub_add_eq_sub_sub,add_comm (u:ℂ),← Complex.ofReal_add]
  rfl

theorem bounded_slice (x L m d e : ℝ) :
    Bornology.IsBounded (atX x (slice L m d e)) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨max (-(x+m)) (x+(L-d)) + max 0 e,?_⟩
  intro z hz
  obtain ⟨a,b,c,h⟩ := atX_slice.mp hz
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  apply add_le_add
  · apply abs_le.mpr
    constructor
    · linarith only [a,le_max_left (-(x+m)) (x+(L-d))]
    · linarith only [b,le_max_right (-(x+m)) (x+(L-d))]
  · exact abs_le.mpr ⟨by linarith only [c,le_max_left (0:ℝ) e], h.le.trans (le_max_right _ _)⟩

theorem open_slice (x L m d e : ℝ) : IsOpen (atX x (slice L m d e)) := by
  apply atX_open
  simp only [slice,ofPred_and]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)) <;>
    exact isOpen_lt (by fun_prop) (by fun_prop)

end UniqueCFT.Entropy.Isolated.Strip
end
