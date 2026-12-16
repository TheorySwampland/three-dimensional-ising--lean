module

public import UniqueCFT.Conformal.Pressure.Split.Balance
public import UniqueCFT.Conformal.Pressure.Displacement
public import UniqueCFT.Conformal.Pressure.Orbit.Scaling

/-! Splitting the positive translation form between the two vector
states of a cut. The modular translate is factored into commuting
contractions. Its energy decays to zero, so the two purification
infima can together consume at most the original energy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge PulseWord.Algebra Filter Set MeasureTheory
open scoped InnerProductSpace ENNReal Topology Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {A : TubeAxis H} {U : Flow (Motion H)} {Ω v : H}
theorem Square.energy_le (p : Square M v) (h : HST M Ω U A)
    (hv : cost A v ≠ ⊤) (hw : cost A p.w ≠ ⊤) :
    cost A p.a + cost A p.b ≤ cost A v + cost A p.w :=
  p.balance h hv hw (fun {_} hx {_} ht => shift_le h.positive hx ht)
    (fun {_} hx => shift_vanish h.positive hx) (cost_average_tendsto h.positive)

namespace HST

variable (h : HST M Ω U A)

include h

/-- A bound at finite modular time, before taking the infimum over
all translates. -/
theorem minima_bound (hv : ‖v‖ = 1) (he : cost A v ≠ ⊤) (t : ℝ) :
    minimum M v A + minimum M.commutant v A ≤
      ENNReal.ofReal (2 * Real.pi) *
        (cost A v + ENNReal.ofReal (Real.exp (-t)) * cost A v) := by
  obtain ⟨p,hp⟩ := Square.of_motion h.cyclic h.dual v t
  have hw : cost A p.w = ENNReal.ofReal (Real.exp (-t)) * cost A v := by
    rw [hp, h.cost_motion]
  have hf : cost A p.w ≠ ⊤ := hw.symm ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top he
  have hl (N : VonNeumannAlgebra H) (x : H) (hx : x ∈ copies N v) :
      minimum N v A ≤ ENNReal.ofReal (2 * Real.pi) * cost A x :=
    iInf_le_of_le x (iInf_le _ hx)
  apply (add_le_add (hl M p.b (p.copies_b hv)) (hl M.commutant p.a (p.copies_a hv))).trans
  rw [← mul_add, add_comm (cost A p.b), ← hw]
  gcongr _ * ?_
  exact p.energy_le h he hf

/-- The sum of the two purification energy infima is bounded by
the energy of every simultaneous representative. -/
theorem minima_le (hv : ‖v‖ = 1) (he : cost A v ≠ ⊤) :
    minimum M v A + minimum M.commutant v A ≤ ENNReal.ofReal (2 * Real.pi) * cost A v := by
  have hd : Tendsto (fun t : ℝ => ENNReal.ofReal (Real.exp (-t)) * cost A v)
      atTop (𝓝 0) := by
    have h₀ := ENNReal.tendsto_ofReal Real.tendsto_exp_neg_atTop_nhds_zero
    simpa only [ENNReal.ofReal_zero, zero_mul] using ENNReal.Tendsto.mul_const h₀ (Or.inr he)
  have hl := ENNReal.Tendsto.const_mul (hd.const_add (cost A v))
    (a := ENNReal.ofReal (2 * Real.pi)) (Or.inr ENNReal.ofReal_ne_top)
  rw [add_zero] at hl
  exact ge_of_tendsto' hl (h.minima_bound hv he)

end HST
end UniqueCFT.Entropy.Pressure
end

