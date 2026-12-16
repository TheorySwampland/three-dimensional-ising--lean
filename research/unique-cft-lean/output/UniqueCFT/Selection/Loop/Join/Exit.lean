module

public import UniqueCFT.Selection.Loop.Join.Opposite
public import UniqueCFT.Entropy.Repair.Exit

/-! The exit contact uses the inner radius and the full outer
radius. Its total gives exactly the factor in the loop price. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Join

open MeasureTheory Real Entropy Entropy.Repair Entropy.Repair.Join AngularProbe
open UniqueCFT.Geometry UniqueCFT.Geometry.FourArc Entropy.Sweep

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile}
    {S : Finset Site → ℝ} {M : ℝ}

def exit : Link :=
  ⟨.exit,p₄,(fun a => Geometry.angle (n₄ a)),false,-1,fun _ => by
    unfold p₄ p₃ p₂ p₁ p₀ arcEnd
    fun_prop⟩

theorem exit_aligned : Aligned exit := by
  intro a β ho hb N R r g hn hR hr _ h₂ ht hg hi
  change N*|-R| ∈ g.interval at hi
  rw [abs_neg,abs_of_pos hR] at hi
  exact trap₄ hn hR hr ho hb ht hg hi h₂

theorem exit_eq (Q : AngularProbe P Ω) (d : LoopData P S M) (a : RepairAperture P)
    (t : ℕ → ℝ) : Q.exitPrice d a t = price exit Q S a t := by
  funext ij z
  simp only [exitPrice,body]
  rfl

end UniqueCFT.Selection.Loop.Join
end
