module

public import UniqueCFT.Lattice.Loop.ContactTightBoundary
public import UniqueCFT.Entropy.Curve.Inset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Filling only the vertical joining edges gives a single formula
for the four windows obtained by choosing either side of the aperture.
The affine allowance is the positive part of a distance to the join. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Tight

open Set Metric Curve Reverse Narrow
open scoped Classical

variable {m L ρ r x y D t : ℝ} {o i b : Bool} {z : ℂ} {A : Set Bool}

def slack (ρ x : ℝ) := max 0 (|x|-ρ/2)

def width (ρ : ℝ) (A : Set Bool) (i : Bool) := if i ∈ A then 2*ρ else ρ/2

def value (ρ x y : ℝ) := x^2+y^2+ρ*slack ρ x

def shape (m L ρ : ℝ) (o : Bool) (A : Set Bool) : Set ℂ :=
  {z | (∀ i, orient i (side m z) < width ρ A i) ∧
    |height m o z-L| < 4*ρ ∧
    ∀ b, radius L ρ b ^ 2 < value ρ (side m z) (high m L ρ o b z)}

def raw (m L ρ : ℝ) (o : Bool) (A : Set Bool) : Set ℂ :=
  innerBase m L ρ o ∪ ⋃ i ∈ A, tightPiece m L ρ o i

theorem width_bds (hρ : 0 < ρ) (A : Set Bool) (i : Bool) :
    ρ/2 ≤ width ρ A i ∧ width ρ A i ≤ 2*ρ := by
  unfold width
  split <;> constructor <;> linarith only [hρ]

theorem value_cont (m L ρ : ℝ) (o b : Bool) :
    Continuous (fun z => value ρ (side m z) (high m L ρ o b z)) := by
  have hx := (lines_side m).cont
  have hy := (lines_high m L ρ o b).cont
  exact ((hx.pow 2).add (hy.pow 2)).add
    (continuous_const.mul (continuous_const.max (hx.abs.sub continuous_const)))

theorem shape_open (m L ρ : ℝ) (o : Bool) (A : Set Bool) : IsOpen (shape m L ρ o A) := by
  have hx : IsOpen {z | ∀ i, orient i (side m z) < width ρ A i} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((lines_side m).sign i).cont continuous_const
  have hy := ((lines_height m o).shift L).abs.cont
  have hu : IsOpen {z | ∀ b, radius L ρ b ^ 2 < value ρ (side m z) (high m L ρ o b z)} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun b => isOpen_lt continuous_const (value_cont m L ρ o b)
  exact hx.inter ((isOpen_lt hy continuous_const).inter hu)

theorem raw_open (m L ρ : ℝ) (o : Bool) (A : Set Bool) : IsOpen (raw m L ρ o A) :=
  (base_inner_open _ _ _ _).union
    (isOpen_iUnion fun _i => isOpen_iUnion fun _ => tightPiece_open _ _ _ _ _)

theorem base_shape (hρ : 0 < ρ) (hz : z ∈ innerBase m L ρ o) : z ∈ shape m L ρ o A := by
  refine ⟨fun i => ?_,hz.2.1,fun b => ?_⟩
  · refine (le_abs_self _).trans_lt ?_
    rw [abs_orient]
    exact hz.1.trans_le (width_bds hρ A i).1
  rw [value,slack,max_eq_left (sub_nonpos.mpr hz.1.le),mul_zero,add_zero]
  exact inner_outside hz b

theorem piece_shape (hρ : 0 < ρ) (hi : i ∈ A) (hz : z ∈ tightPiece m L ρ o i) :
    z ∈ shape m L ρ o A := by
  have he : |side m z| = orient i (side m z) := by
    rw [← abs_orient i,abs_of_pos ((half_pos hρ).trans hz.1.1)]
  refine ⟨fun j => ?_,hz.1.2.2,fun b => ?_⟩
  · by_cases hh : i = j
    · subst j
      rw [width,ite_eq_left hi]
      exact hz.1.2.1
    have hj : j = !i := by cases i <;> cases j <;> simp_all
    rw [hj,orient_not]
    exact lt_of_lt_of_le (by linarith only [hz.1.1,hρ]) (width_bds hρ _ _).1
  rw [value,slack,he,max_eq_right (sub_nonneg.mpr hz.1.1.le)]
  exact hz.2 b

theorem raw_shape (hρ : 0 < ρ) : raw m L ρ o A ⊆ shape m L ρ o A := by
  intro z hz
  rcases hz with hz|hz
  · exact base_shape hρ hz
  obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
  exact piece_shape hρ hi hz

theorem shape_box (hρ : 0 < ρ) (hz : z ∈ shape m L ρ o A) : z ∈ Reverse.box m L ρ o := by
  have h₁ : side m z < 2*ρ := (hz.1 false).trans_le (width_bds hρ A false).2
  have h₂ : -side m z < 2*ρ := (hz.1 true).trans_le (width_bds hρ A true).2
  exact ⟨abs_lt.mpr (by constructor <;> linarith only [h₁,h₂,hρ]),by linarith only [hz.2.1,hρ]⟩

theorem into_raw (hz : z ∈ shape m L ρ o A) (he : |side m z| ≠ ρ/2) : z ∈ raw m L ρ o A := by
  rcases he.lt_or_gt with hl|hl
  · left
    have hh (b : Bool) := hz.2.2 b
    simp only [value,slack,max_eq_left (sub_nonpos.mpr hl.le),mul_zero,add_zero] at hh
    refine ⟨hl,hz.2.1,hh false,?_⟩
    rw [sub_sq_comm]
    exact hh true
  right
  obtain ⟨i,hi⟩ : ∃ i, |side m z| = orient i (side m z) := by
    rcases le_total 0 (side m z) with hp|hp
    · exact ⟨false,abs_of_nonneg hp⟩
    exact ⟨true,abs_of_nonpos hp⟩
  have hw := hz.1 i
  have hg : i ∈ A := by
    by_contra hn
    rw [width,ite_eq_right hn,← hi] at hw
    exact hl.not_ge hw.le
  rw [width,ite_eq_left hg] at hw
  refine mem_iUnion₂.mpr ⟨i,hg,⟨hl.trans_eq hi,hw,hz.2.1⟩,fun b => ?_⟩
  have hu := hz.2.2 b
  rwa [value,slack,max_eq_right (sub_nonneg.mpr hl.le),hi] at hu

theorem shape_diff (s : Size L ρ r) (m : ℝ) (o : Bool) (A : Set Bool) :
    CurveCover (shape m L ρ o A \ raw m L ρ o A) := by
  apply (portSeam_cover m L ρ).mono
  intro z hz
  exact half_mem_portSeam (s.in_bound (shape_box s.pos hz.1))
    (by_contra fun hn => hz.2 (into_raw hz.1 hn))

end UniqueCFT.Entropy.Sweep.ArcLoop.Tight
end
