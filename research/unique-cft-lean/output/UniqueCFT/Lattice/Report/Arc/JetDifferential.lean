module

public import UniqueCFT.Analysis.Rigidity.Arc.Tangent
public import UniqueCFT.Lattice.Report.Arc.Differential
public import UniqueCFT.Lattice.Report.Arc.SquareLift

/-! Actual real and complex arc differentials for the resampling
and posterior identities. Complex first variations occupy the
square-zero summand of the target algebra, so even a nonreal first
coefficient is retained with its full derivative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open Report.Null (Base)
open Report.Arc (Differential)

namespace Jet

def base (n : ℕ) : Base (Jet ℝ n) where
  residue := constant ℝ n
  order := n+1
  nil := constant_nil ℝ n

def derivative (n : ℕ) : Differential (Jet ℝ (n+1)) (Jet ℝ n) where
  project := project n
  dot := dot n
  leibniz := dot_mul

theorem derivative_separates (n : ℕ) (x : Jet ℝ (n+1))
    (hc : (base (n+1)).residue x = 0) (hd : (derivative n).dot x = 0) :
    x = 0 := constant_dot hc hd

end Jet

namespace RealJet

def base (n : ℕ) : Base (RealJet n) where
  residue := residue n
  order := n+1
  nil := residue_nil n

end RealJet

namespace TangentJet

def base (n : ℕ) : Base (TangentJet n) :=
  (RealJet.base n).squareLift (value n) kernel_mul

end TangentJet

namespace RealJet

def derivative (n : ℕ) : Differential (RealJet (n+1)) (TangentJet n) where
  project := (TangentJet.embed n).comp (project n)
  dot := (TangentJet.velocity n).comp (dot n)
  leibniz x y := by
    simp only [LinearMap.comp_apply,AlgHom.comp_apply,dot_mul,map_add,
      TangentJet.velocity_mul,TangentJet.mul_velocity]

variable {n : ℕ}

theorem derivative_separates (n : ℕ) (x : RealJet (n+1))
    (hc : (base (n+1)).residue x = 0) (hd : (derivative n).dot x = 0) :
    x = 0 := separate hc ((map_eq_zero_iff _ (TangentJet.velocity_injective n)).mp hd)

theorem derivative_project (x : RealJet (n+1)) :
    TangentJet.value n ((derivative n).project x) = project n x := rfl

theorem derivative_residue (x : RealJet (n+1)) :
    (TangentJet.base n).residue ((derivative n).project x) =
      (base (n+1)).residue x := residue_project x

theorem derivative_joint (n : ℕ) (x : RealJet (n+1)) (hp : (derivative n).project x = 0)
    (hd : (derivative n).dot x = 0) : x = 0 := by
  apply derivative_separates n x _ hd
  rw [←derivative_residue,hp,map_zero]

theorem derivative_killed {x y : RealJet (n+1)} (hx : (base (n+1)).residue x = 0)
    (hy : (derivative n).project y = 0) : x*y = 0 := by
  apply project_killed hx
  rw [←derivative_project,hy,map_zero]

end RealJet
end UniqueCFT.Rigidity.Arc
end
