module

public import UniqueCFT.Lattice.Fusion.Boundary

/-! The normalized two-ghost response has a uniform outer-product
approximation. Every use of currents is on a finite graph. The volume
limit is taken only after fixing the two probe meshes and the shells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.BoxHit (density density_pos)
open Mixing Filter
open scoped Topology

theorem pairApproximation (ν : CriticalState) : PairApproximation ν := by
  intro C hc ε he
  have hk : 1 ≤ 20*C^3 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hc)
  obtain ⟨N, δ, hn, hd, hr⟩ := choose_reading hk (half_pos he)
  obtain ⟨η, τ, h, hτ⟩ := choose_tolerance hc hd (half_pos he)
  refine ⟨N, η, h.positive, h.small, ?_⟩
  intro n m D l p f g hf hg hs ht ho
  have hb := l.approx_box p hf hg h hn hr hs ht ho
  obtain ⟨_, hu, hv, _⟩ := hb.exists
  refine ⟨hu, hv, ?_⟩
  let α := Real.sqrt (density ν n)
  let β := Real.sqrt (density ν m)
  have hl := (tendsto_ghost ν p hf hg l.inner_pos l.outer_pos).const_mul (α / β)
  have hlim := (hl.sub_const (innerMean ν p n D N f * outerReading ν p m g)).abs
  change |sinhQuotient ν p n m f g / (β / α) - innerMean ν p n D N f * outerReading ν p m g| ≤ ε
  rw [show sinhQuotient ν p n m f g / (β / α) =
      α / β * sinhQuotient ν p n m f g by rw [div_div_eq_mul_div, mul_comm, mul_div_right_comm]]
  apply le_of_tendsto hlim
  filter_upwards [hb] with L hL
  exact hL.2.2.trans ((add_le_add le_rfl hτ).trans_eq (add_halves ε))

end UniqueCFT.Fusion

end
