module

public import UniqueCFT.Entropy.Pulse.Refinement

/-! Terminal matrix tests restricted to the actual constant-speed
arms of one row. No approximation assumption is made on arbitrary
bounded spacetime regions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Row

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Filter Sweep Schedule
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R L z g : ℝ} {c : ℝ → ℝ → ℝ}

/-- Only these countably many open arm algebras occur at the limit. -/
def Tests (q : Row N Ω c R L z) : Prop :=
  ∀ n i, Nonempty (CompactTests N (constantArm R L (mean (q.τ n) (q.k n)) i))

variable (q : Row N Ω c R L z) (v : Vacuum Ω) (hl : Local N.alg)
    (hJ : Reflection N Ω) (ht : q.Tests) (hd : ArmLaw c g)

def pulseRow_of_tests : PulseRow Ω (N.alg (disk R)) c z :=
  q.pulseRowOfTests v hl hJ (fun n i => (ht n i).some)
    (fun n => (q.reads n).finite v hl hJ (q.lower n) (q.upper n)
      (fun i => (ht n i).some) hd q.positive)

include v hl hJ ht hd in
theorem vanishing_of_tests (he : armSlope c = z) :
    Tendsto (fun n => (terminal N Ω R L (q.τ n) (q.k n)).toReal) atTop (𝓝 0) :=
  (q.pulseRow_of_tests v hl hJ ht hd).vanishing v hd he

end UniqueCFT.Entropy.Pulse.Row
end
