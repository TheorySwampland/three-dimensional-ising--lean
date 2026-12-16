module

public import UniqueCFT.Entropy.Inner.Rectangle.Layout
public import UniqueCFT.Entropy.Inner.Rectangle.Clip

/-! A finite list of oriented rectangular estimates. The ambient volume
can depend on all the listed rectangles. A uniform threshold over
arbitrary real coordinates is unnecessary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

open Partition

def InBox (s : ℝ) (i j : Bool) (a b c d : ℝ) (z : ℂ) : Prop :=
  a*s ≤ axis i z.re ∧ axis i z.re ≤ b*s ∧ c*s ≤ axis j z.im ∧ axis j z.im ≤ d*s

def AwayBox (s : ℝ) (i j : Bool) (a b c d : ℝ) (z : ℂ) : Prop :=
  (a-1)*s < axis i z.re → axis i z.re < (b+1)*s →
  (c-1)*s < axis j z.im → axis j z.im < (d+1)*s → False

variable {ι : Type*} [DecidableEq ι]

def Charge (U : Finset ι) (S : Finset ι → Finset ι → ℝ) (pos : ι → ℂ)
    (s e : ℝ) (i j : Bool) (a b c d : ℝ) : Prop :=
  ∀ P Q : Set ℂ, (∀ z ∈ P, InBox s i j a b c d z) →
    (∀ z ∈ Q, AwayBox s i j a b c d z) → Budget U S (clip U pos P) (clip U pos Q) e

structure Fees (U : Finset ι) (S : Finset ι → Finset ι → ℝ) (pos : ι → ℂ) (s e : ℝ) : Prop where
  opening : Charge U S pos s e true true (-30) 30 (-986) 986
  guards : ∀ i, Charge U S pos s e i true 29 5001 (-985) 985
  cuts : ∀ i j, Charge U S pos s e i j 30 5000 982 984
  far : ∀ i, Charge U S pos s e i true 30 5000 (-982) 982
  split : Charge U S pos s e true true (-5001) 5001 980 1000

end UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
end
