module

public import UniqueCFT.Entropy.Repair.Cost
public import UniqueCFT.Entropy.Repair.Parameter
public import UniqueCFT.Entropy.Loop.Splice.Disk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The signed radius and its opposite at an internal join or the
exit of the four-arc repair. The exit uses the full base circle on
the positive side, so its total radius is twice the other totals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join

open Geometry Geometry.FourArc Sweep Sweep.Anchor Set MeasureTheory

inductive Role
  | first
  | second
  | exit

structure Link where
  role : Role
  vertex : ℝ → ℝ → ℝ → Plane
  bearing : ℝ → ℝ
  enlarge : Bool
  direction : ℝ
  measurable : ∀ a, Measurable (fun z : ℝ × ℝ => vertex z.1 z.2 a)

namespace Link

variable (j : Link)

def signed (R r : ℝ) := match j.role with
  | .first => r
  | .second => -R
  | .exit => -R

def opposite (R r : ℝ) := match j.role with
  | .first => R
  | .second => r
  | .exit => R+2*r

def total (s : ℝ) := match j.role with
  | .first => s
  | .second => s
  | .exit => 2*s

def chart (s y : ℝ) := match j.role with
  | .first => (s-y,y)
  | .second => (y,s-y)
  | .exit => (y,s-y)

def normalized (z : ℝ × ℝ) := match j.role with
  | .first => z
  | .second => (z.1,z.1-z.2)
  | .exit => (z.1,z.1-z.2)

theorem chart_measurable : Measurable (fun z : ℝ × ℝ => j.chart z.1 z.2) := by
  unfold chart
  cases j.role <;> fun_prop

theorem chart_normalized (R r : ℝ) :
    j.chart (j.normalized (R+r,r)).1 (j.normalized (R+r,r)).2 = (R,r) := by
  unfold normalized chart
  cases j.role <;> simp

theorem total_range {s : ℝ} (hs : s ∈ Icc (1/2:ℝ) 6) : j.total s ∈ Icc (1/2:ℝ) 12 := by
  unfold total
  cases j.role <;> constructor <;> linarith only [hs.1,hs.2]

theorem total_eq {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    j.total (R+r) = j.opposite R r + |j.signed R r| := by
  unfold total opposite signed
  cases j.role <;> simp only [abs_neg,abs_of_pos hr,abs_of_pos hR] <;> ring

def side (N R r a : ℝ) := localSide (FourArc.region (N*R) (N*r) a)
  N (j.vertex R r a) (j.bearing a) (j.signed R r) j.direction

/-- A synthetic opposite shoulder can be adjoined inside a true arc.
Pressure monotonicity then bounds the original one-sided deficit. -/
def compared (N R r a β : ℝ) :=
  if j.enlarge then j.side N R r a ∪
    Shoulder.joint (N*|j.signed R r|) β (N*j.opposite R r) β
  else j.side N R r a

def cost (S : Finset Site → ℝ) (N R r a β : ℝ) :=
  a * (j.total (R+r) * mismatch S (j.compared N R r a β)
    (Shoulder.joint (N*|j.signed R r|) β (N*j.opposite R r) β) N |j.signed R r| β)

theorem cost_nonneg (S : Finset Site → ℝ) (N : ℝ) {R r a : ℝ} (ht : 0 ≤ R+r)
    (ha : 0 ≤ a) (β : ℝ) : 0 ≤ j.cost S N R r a β := by
  have hu : 0 ≤ j.total (R+r) := by
    unfold total
    cases j.role <;> linarith only [ht]
  exact mul_nonneg ha (mul_nonneg hu (mismatch_nonneg _ _ _ _ (abs_nonneg _) _))

def Trapped (a β : ℝ) :=
  ∀ {N R r : ℝ} {g : Bend}, 0 < N → 0 < R → 0 < r → r ≤ 2*R → R ≤ 2*r →
    g.T = N*j.total (R+r) → g.Opening β → N*|j.signed R r| ∈ g.interval →
    g.Trap (g.T/128) (N*|j.signed R r|)
      (g.localAt (N*|j.signed R r|) ⁻¹' j.compared N R r a β)

end Link
end UniqueCFT.Entropy.Repair.Join
end
