module

public import NonGaussianQFT.Annulus.Basic
public import NonGaussianQFT.Energy.TentCost

/-! A potential which equals the test on the attached sites.
At each radius only the charge still needed to reach the target is added.
A point with too little mass at every radius is handled separately. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

open Classical

/-- The sites which can influence a tent, including its largest layer. -/
def patch (a : Site) (s : ℕ) : Finset Site := translate a (box (s + s/4))

/-- A clipped superposition of squared bumps. The slope of the square
root is controlled by the vector of individual bump slopes. -/
def cover (ν : CriticalState) (r : ℕ) (U : Finset Site) : Profile :=
  Finsupp.mapRange (min (1 : ℝ)) (by norm_num)
    ((64 / boxSusceptibility ν r) •
      ∑ w ∈ U, Finsupp.mapRange (fun t : ℝ => t ^ 2) (by norm_num) (shift w (tent (8*r))))

theorem cover_apply (ν : CriticalState) (r : ℕ) (U : Finset Site) (x : Site) :
    cover ν r U x = min 1 ((64 / boxSusceptibility ν r) *
      ∑ w ∈ U, tent (8*r) (x-w) ^ 2) := by
  simp [cover, Finsupp.coe_finsetSum]

theorem cover_nonneg (ν : CriticalState) (r : ℕ) (U : Finset Site) (x : Site) :
    0 ≤ cover ν r U x := by
  rw [cover_apply]
  have hp := ν.boxSusceptibility_pos r
  exact le_min zero_le_one (by positivity)

theorem cover_le_one (ν : CriticalState) (r : ℕ) (U : Finset Site) (x : Site) :
    cover ν r U x ≤ 1 := by rw [cover_apply]; exact min_le_left _ _

/-- Keep the whole patch through the first `n` layers. Starting at the
next layer a site is used only if its preceding prefix is deficient. -/
def selected (ν : CriticalState) (d t N n : ℕ) (α : ℝ) (a : Site) (A : Finset Site)
    (j : ℕ) : Finset Site :=
  (A ∩ patch a (rad d t N 0)).filter fun w =>
    j < n ∨ prefixScore ν d t N j w A < α * (j : ℝ)

def layer (ν : CriticalState) (d t N n : ℕ) (α : ℝ) (a : Site) (A : Finset Site)
    (j : ℕ) : Profile :=
  cover ν (rad d t N (j+1)) (selected ν d t N n α a A j)

/-- Allocate only the unused part of the target `T` at a given site. -/
def share (b : ℕ → Profile) (T : ℝ) (j : ℕ) (x : Site) : ℝ :=
  min (b j x) (max 0 (T - ∑ l ∈ Finset.range j, b l x))

def piece (v : Profile) (b : ℕ → Profile) (T : ℝ) (j : ℕ) : Profile :=
  Finsupp.onFinset v.support (fun x => v x * share b T j x) fun _ hx =>
    Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hx)

@[simp] theorem piece_apply (v : Profile) (b : ℕ → Profile) (T : ℝ) (j : ℕ) (x : Site) :
    piece v b T j x = v x * share b T j x := rfl

def fill (v : Profile) (b : ℕ → Profile) (T : ℝ) (N : ℕ) : Profile :=
  T⁻¹ • ∑ j ∈ Finset.range N, piece v b T j

/-- Truncate the remaining error exactly on attached sites. -/
def corrected (v : Profile) (b : ℕ → Profile) (T : ℝ) (N : ℕ) (A : Finset Site) : Profile :=
  (v - fill v b T N).filter (fun x => x ∉ A)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
