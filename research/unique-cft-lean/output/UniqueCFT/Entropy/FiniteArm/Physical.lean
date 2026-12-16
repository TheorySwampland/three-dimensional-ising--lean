module

public import UniqueCFT.Entropy.FiniteArm.Net
public import UniqueCFT.Entropy.WordPhysical

/-!
# A positive-step comparison on a spatial pulse table

The contact law needs a finite bound for each fixed first arm. Its
right derivative at the origin may be infinite.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.FiniteArm

open Sweep PulseWord PulseWord.Path PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {c : ℝ → ℝ → ℝ} {h b R l A e i E : ℝ}

theorem flat_rule (T : Table Ω c h b) (hd : Law c) (hh : 0 < h) :
    FlatRule T.loss T.signed h (armLimit c) where
  cap := T.flat_zero
  cut m := by
    rw [Table.loss, T.straight, hd.defect (by positivity) (by positivity)]
    rw [show 4*h + 4*m*h = 4*(m+1 : ℝ)*h by ring]
  nonneg _ := hd.limit_nonneg (by positivity)

theorem fixed_table (T : Table Ω c h b) (v : Vacuum Ω) (hd : Law c)
    (hh : 0 < h) : Fixed T.loss T.signed (armLimit c) h b := by
  obtain ⟨K, hk, he⟩ := T.extend
  obtain ⟨C, hi⟩ := T.coarse
  apply Fixed.of_openings v.chain v.symmetric v.dual T.cuts (T.finite v) rfl T.openings
    hk _ hi (flat_rule T hd hh) hh T.guard
  intro p i
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (he p i)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Finite equal arms give a usable comparison before any limit in
the pulse length. -/
theorem short_of_cuts {d : Path → Path → ℝ} {I : Path → ℝ}
    (hd : Law c) (hh : 0 ≤ h)
    (h₁ : d [.pulse true] [.pulse false, .pulse false, .pulse true] ≤ c h h + e)
    (h₂ : d [.pulse false] [.pulse false, .pulse true] ≤ c h h + e)
    (h₃ : d [.pulse false] [.pulse true] ≤ c h h + e)
    (hc : |I (pulses period)| ≤ e) : Short d I (armLimit c) h e := by
  have he : c h h = shortCost (armLimit c) h := by
    rw [hd.defect hh hh, shortCost, two_mul, two_mul]
  rw [he] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃,hc⟩

theorem table_rate (T : Table Ω c (2*l*R) b) (v : Vacuum Ω) (hd : Law c)
    (hR : 0 < R) (hl : 0 < l) (hA : 4 ≤ A)
    (hs : Short T.loss T.signed (armLimit c) (A * (2*l*R)) e)
    (hcap : 2 * R * b ≤ -(2 * R * i) + E) :
    R * i ≤ secant (armLimit c) R (8*l) +
      (3*A/2) * (secant (armLimit c) R (8*l) - secant (armLimit c) R (4*A*l)) +
        e / (2*l) + E / 2 :=
  finite_rate hR hl hA (fixed_table T v hd (by positivity)) hs hd.ratio_antitone hcap

end UniqueCFT.Entropy.FiniteArm
end
