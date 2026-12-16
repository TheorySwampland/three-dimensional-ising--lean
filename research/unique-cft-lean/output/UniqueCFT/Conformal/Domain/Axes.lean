module

public import UniqueCFT.Conformal.Spectrum.Physical
public import UniqueCFT.Conformal.Spectrum.Tube
public import UniqueCFT.Field.GNS.Unitary
public import UniqueCFT.Conformal.Domain.JointAlgebra

/-! An explicit frame of three future-directed axes in spacetime.
Their sum is the unit time direction, so a time shift translates all
three real coordinates by the same amount. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open GNS.Spectrum Filter
open scoped Topology

namespace Axes

def first : Point 2 := ![1/4, 1/4, 0]
def second : Point 2 := ![1/4, 0, 1/4]
def third : Point 2 := ![1/2, -(1/4), -(1/4)]

theorem first_future : first ∈ closedFutureCone 2 := by
  norm_num [closedFutureCone, square_eq, first, Fin.sum_univ_two]

theorem second_future : second ∈ closedFutureCone 2 := by
  norm_num [closedFutureCone, square_eq, second, Fin.sum_univ_two]

theorem third_future : third ∈ closedFutureCone 2 := by
  norm_num [closedFutureCone, square_eq, third, Fin.sum_univ_two]

theorem axes_sum : first + second + third = (1 : ℝ) • time := by
  funext i
  fin_cases i <;> norm_num [first, second, third, time]

def point (a b c : ℝ) : Point 2 := a • first + (b • second + c • third)

theorem point_add (a b c r s t : ℝ) :
    point a b c + point r s t = point (a+r) (b+s) (c+t) := by
  simp only [point, add_smul]
  abel

theorem point_diag (s : ℝ) : point s s s = s • time := by
  rw [point, ← smul_add, ← smul_add, ← add_assoc, axes_sum, one_smul]

theorem onto (x : Point 2) : ∃ a b c : ℝ, point a b c = x := by
  refine ⟨x 0 + 3*x 1 - x 2, x 0 - x 1 + 3*x 2, x 0 - x 1 - x 2, ?_⟩
  funext i
  fin_cases i <;> norm_num [first, second, third, point] <;> ring

theorem continuous_point : Continuous (fun y : ℝ × ℝ × ℝ => point y.1 y.2.1 y.2.2) := by
  unfold point
  fun_prop

/-- Any open neighborhood contains a nondegenerate real edge box. -/
theorem box {P : Point 2 → Prop} {x : Point 2} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ a b c d : ℝ, 0 < d ∧ ∀ r s t : ℝ, |r-a| < d → |s-b| < d → |t-c| < d →
      P (point r s t) := by
  obtain ⟨a, b, c, rfl⟩ := onto x
  have he := (continuous_point.tendsto (a,b,c)).eventually h
  obtain ⟨d, hd, hbox⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨a, b, c, d, hd, fun r s t hr hs ht => hbox (show (r,s,t) ∈ Metric.ball (a,b,c) d from ?_)⟩
  simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] using And.intro hr ⟨hs,ht⟩

variable (R : WightmanFamily 2)

def realFrame : Frame (GNS.timeGroup R time) :=
  frame R first second third first_future second_future third_future time

def heatTube : Tube (timeHeat R) 1 :=
  tube R first second third first_future second_future third_future time time_future
    zero_le_one axes_sum

theorem move (a b c : ℝ) :
    (realFrame R).move a b c = GNS.translation R (point a b c) :=
  frame_move R first second third first_future second_future third_future time a b c

theorem zero (x : GNS.space R) : (realFrame R).move 0 0 0 x = x := by
  rw [move, point_diag, zero_smul, GNS.translation_zero, one_apply_eq_self]

theorem orbit (a b c z r s t : ℝ) (x : GNS.space R) :
    (heatTube R).orbit ((realFrame R).move a b c x) z r s t =
      GNS.translation R (point (r+a+z) (s+b+z) (t+c+z)) x := by
  rw [heatTube, tube_orbit_real, move, ← ContinuousLinearMap.comp_apply, ← GNS.translation_add,
    one_mul, ← point_diag, ← point_add, ← point_add]
  simp only [point]
  congr 1
  abel

end Axes
end UniqueCFT.Diamond.Domain
end
