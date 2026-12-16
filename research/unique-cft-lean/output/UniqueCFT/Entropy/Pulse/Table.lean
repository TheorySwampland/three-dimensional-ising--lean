module

public import UniqueCFT.Entropy.Pulse.Gluing
public import UniqueCFT.Entropy.Pulse.Rounding

/-! The actual geometric table of a pulse schedule. Both the straight
entries and all repeated-sign entries follow from the integrated word
geometry. Only the cap, opening and one-step estimates are additional
inputs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Sweep Filter
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R h τ k b : ℝ} {c : ℝ → ℝ → ℝ}

theorem full_flats (N : Net H) (Ω : H) (R h τ k : ℝ) (m : ℕ) :
    full N Ω R h τ k [.flat] (Path.flats m) =
      (spatialGain Ω).cut.info (N.alg (arm R (4*h) false 0 0))
        (N.alg (disk R)) (N.alg (arm R (4*m*h) true 0 0)) := by
  have he := pathArm_flats R h τ k false 1
  rw [Nat.cast_one, mul_one] at he
  rw [full, show [Stroke.flat] = Path.flats 1 from rfl, he, pathArm_flats]
  rfl

theorem readsRun_of_full {T : Path.Table Ω c h b} (hh : 0 < h)
    (hτ : 0 < τ) (hτ' : τ < 1/4) (he : T.full = full N Ω R h τ k) (m : ℕ) (i : Bool) :
    ReadsRun T N R τ k m i := by
  simp only [ReadsRun, he, full, pathArm_run R k _ _ _ hh hτ hτ']
  rfl

/-- Information estimates on the concrete arm assignment. There is
no separate straight-arm or repeated-pulse identity to check. -/
structure Costs (N : Net H) (Ω : H) (R h τ k b : ℝ) where
  signed : Path → ℝ
  openings : Path.Openings (spatialGain Ω) (fun p q => (full N Ω R h τ k p q).toReal) signed
  extend : ∃ K : ℝ, 0 ≤ K ∧ ∀ p i,
    full N Ω R h τ k p [i] ≤ ENNReal.ofReal (K * (1 + p.length : ℝ))
  coarse : ∃ C, Path.LinearCap signed C
  flat_zero : ∀ m, signed (Path.flats m) = 0
  guard : limsup (Path.capRate signed h) atTop ≤ b

def Costs.table (d : Costs N Ω R h τ k b) (hh : 0 < h)
    (hc : (spatialGain Ω).cut.Realizes (full N Ω R h τ k)) :
    Path.Table Ω (netContact Ω (planeNet N) R) h b where
  full := full N Ω R h τ k
  signed := d.signed
  cuts := hc
  openings := d.openings
  extend := d.extend
  coarse := d.coarse
  flat_zero := d.flat_zero
  straight := straight_of_flat N Ω hh hc (fun m _ => full_flats N Ω R h τ k m)
  guard := d.guard

theorem Costs.readsRun (d : Costs N Ω R h τ k b) (hh : 0 < h)
    (hc : (spatialGain Ω).cut.Realizes (full N Ω R h τ k))
    (hτ : 0 < τ) (hτ' : τ < 1/4) (m : ℕ) (i : Bool) :
    ReadsRun (d.table hh hc) N R τ k m i :=
  readsRun_of_full hh hτ hτ' rfl m i

end UniqueCFT.Entropy.Pulse
end
