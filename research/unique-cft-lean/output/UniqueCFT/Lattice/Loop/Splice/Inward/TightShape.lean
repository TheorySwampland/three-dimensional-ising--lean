module

public import UniqueCFT.Lattice.Loop.Splice.Inward.TightBoundary
public import UniqueCFT.Entropy.Curve.Inset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The shape filled across the joining arcs. Keeping an old wing means
using the smaller upper disk as the constraint on that side. The
opposite disk can have arbitrary radius above the original one.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Metric Curve Anchor

variable (p : Track)

def hub : ℂ := ⟨0,-p.ρ/2⟩

def limWidth (A : Set Bool) (i : Bool) : ℝ := by
  classical
  exact if i ∈ A then 2*p.ρ else p.ρ/2

def extra (z : ℂ) := p.ρ * max 0 (|z.re|-p.ρ/2)

def fitsDisk (D : ℝ) (w z : ℂ) := D^2 < dist z w ^ 2 + p.extra z

def solid (A : Set Bool) : Set ℂ :=
  {z | |z.im| < 4*p.ρ ∧ (∀ i, orient i z.re < p.limWidth A i) ∧
    (∀ j, p.fitsDisk (Vertical.radius p j) (Vertical.focus p j) z) ∧
    (∀ i, i ∈ A ∨ orient i z.re < 0 ∨ p.fitsDisk p.s (-pole p.s) z)}

def selected (A : Set Bool) := p.core ∪ ⋃ i ∈ A, p.tight i

def opened (A : Set Bool) := interior p.core ∪ ⋃ i ∈ A, interior (p.tight i)

variable {p} {A : Set Bool} {z : ℂ} {i : Bool}

theorem extra_nonneg (p : Track) (z : ℂ) : 0 ≤ p.extra z :=
  mul_nonneg p.size.le (le_max_left _ _)

theorem extra_zero (p : Track) (hx : |z.re| ≤ p.ρ/2) : p.extra z = 0 := by
  rw [extra,max_eq_left (sub_nonpos.mpr hx),mul_zero]

theorem extra_continuous (p : Track) : Continuous p.extra :=
  continuous_const.mul (continuous_const.max (Complex.continuous_re.abs.sub continuous_const))

theorem fits_open (p : Track) (D : ℝ) (w : ℂ) : IsOpen {z | p.fitsDisk D w z} :=
  isOpen_lt continuous_const (((continuous_id'.dist continuous_const).pow 2).add p.extra_continuous)

theorem fits_of_outside (p : Track) {D : ℝ} {w : ℂ} (hd : 0 < D) (hz : D < dist z w) :
    p.fitsDisk D w z :=
  ((sq_lt_sq₀ hd.le dist_nonneg).mpr hz).trans_le (le_add_of_nonneg_right (p.extra_nonneg _))

theorem re_orient_continuous (i : Bool) : Continuous (fun z : ℂ => orient i z.re) := by
  cases i
  · exact Complex.continuous_re
  exact Complex.continuous_re.neg

theorem solid_open (p : Track) (A : Set Bool) : IsOpen (p.solid A) := by
  have hw : IsOpen {z : ℂ | ∀ i, orient i z.re < p.limWidth A i} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (re_orient_continuous i) continuous_const
  have hf : IsOpen {z | ∀ j, p.fitsDisk (Vertical.radius p j) (Vertical.focus p j) z} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => p.fits_open _ _
  have hg : IsOpen {z : ℂ | ∀ i, i ∈ A ∨ orient i z.re < 0 ∨ p.fitsDisk p.s (-pole p.s) z} := by
    rw [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    by_cases hi : i ∈ A
    · simp [hi]
    simp only [hi,false_or]
    exact (isOpen_lt (re_orient_continuous i) continuous_const).union (p.fits_open _ _)
  exact (isOpen_lt Complex.continuous_im.abs continuous_const).inter (hw.inter (hf.inter hg))

theorem opened_open (p : Track) (A : Set Bool) : IsOpen (p.opened A) :=
  isOpen_interior.union (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior)

theorem limWidth_bounds (p : Track) (A : Set Bool) (i : Bool) :
    p.ρ/2 ≤ p.limWidth A i ∧ p.limWidth A i ≤ 2*p.ρ := by
  unfold limWidth
  split <;> constructor <;> linarith only [p.size]

theorem solid_x (hz : z ∈ p.solid A) : |z.re| < 2*p.ρ :=
  abs_lt.mpr ⟨neg_lt.mp ((show -z.re < p.limWidth A true from hz.2.1 true).trans_le
    (p.limWidth_bounds A true).2), (hz.2.1 false).trans_le (p.limWidth_bounds A false).2⟩

theorem solid_bounded (p : Track) (A : Set Bool) : Bornology.IsBounded (p.solid A) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨6*p.ρ,fun z hz => ?_⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith only [solid_x hz,hz.1])

theorem core_upper (hz : z ∈ p.core) : p.s < dist z (-pole p.s) := by
  rcases hz.1 with hh|hh
  · have hy := (pole_below (z := z) (r := p.r) hh).2.2
    have hp := p.rad.trans_le p.upper
    rw [← sq_lt_sq₀ hp.le dist_nonneg,← sub_pos,upper_sq]
    linarith only [sq_nonneg z.re,sq_nonneg z.im,mul_neg_of_pos_of_neg hp hy]
  exact lt_of_not_ge hh.2.2

theorem core_solid (hz : z ∈ p.core) : z ∈ p.solid A := by
  refine ⟨hz.2.2.1,fun j => ?_,fun j => ?_,fun _ =>
    Or.inr (Or.inr (p.fits_of_outside (p.rad.trans_le p.upper) (core_upper hz)))⟩
  · exact ((le_abs_self _).trans_eq (abs_orient _ _)).trans_lt
      (hz.2.1.trans_le (p.limWidth_bounds A j).1)
  apply p.fits_of_outside (Vertical.radius_pos _ _)
  cases j
  · exact (p.core_arcs hz).2
  exact (p.core_arcs hz).1

theorem tight_solid (hi : i ∈ A) (hz : z ∈ p.tight i) : z ∈ p.solid A := by
  have hn (j : Bool) (hj : j ≠ i) : orient j z.re < 0 := by
    have he : j = !i := by cases i <;> cases j <;> simp_all
    rw [he,orient_not]
    exact neg_lt_zero.mpr hz.1.2.1
  refine ⟨hz.1.1,fun j => ?_,hz.2,fun j => ?_⟩
  · by_cases hj : j = i
    · subst j
      rw [limWidth,ite_eq_left hi]
      exact hz.1.2.2.1
    exact (hn j hj).trans_le ((half_pos p.size).le.trans (p.limWidth_bounds A j).1)
  by_cases hj : j = i
  · exact Or.inl (hj.symm ▸ hi)
  exact Or.inr (Or.inl (hn j hj))

theorem selected_solid (p : Track) (A : Set Bool) : p.selected A ⊆ p.solid A := by
  intro z hz
  rcases hz with hz|hz
  · exact core_solid hz
  obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp hz
  exact tight_solid hi he

theorem opened_selected (p : Track) (A : Set Bool) : p.opened A ⊆ p.selected A :=
  union_subset_union interior_subset (iUnion₂_mono fun _ _ => interior_subset)

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
