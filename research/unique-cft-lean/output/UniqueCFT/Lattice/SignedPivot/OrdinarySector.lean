module

public import UniqueCFT.Lattice.SignedPivot.OrdinaryProfile
public import UniqueCFT.Lattice.Fusion.GhostBound

/-! Simultaneous ordinary-source inputs for the comparison with
two added spins. The finite box threshold is independent of the
two magnetic coupling arrays. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Filter
open IsingI.BoxHit (density density_pos)

variable {ν : CriticalState} {n m D N L : ℕ} {C ε : ℝ}


private theorem ordinary_free (h k : ↥(box L) → ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (u v : ↥(box L)) :
    (ghost (Grid.graph (box L)) h k hh hk).corrIn (ordinary Finset.univ)
      (.inl u) (.inl v) = (Grid.graph (box L)).corr Finset.univ u v := by
  rw [ghost_corrIn_ordinary]
  simp [RandomCurrent.Graph.corrIn]

theorem LegBounds.reference (l : LegBounds ν n m D N C ε) (hc : 1 ≤ C)
    (he : 0 < ε) (he' : ε ≤ 1) {K δ : ℝ} (hk : 4*C ≤ K) (hd : 4*ε ≤ δ) :
    ∀ᶠ L : ℕ in atTop, ∀ u v : ↥(box L), latticeRadius u.val ≤ 3*n →
      m ≤ 2*latticeRadius v.val → v.val ∈ box m →
      ∀ (h k : ↥(box L) → ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k),
        let G := ghost (Grid.graph (box L)) h k hh hk
        let B := ordinary (Finset.univ : Finset ↥(box L))
        let S := (fun i : Fin N => evenShell (shellRadius n D i))
        let z : Site → ↥(box L) ⊕ Bool := fun x => .inl (atSite L x)
        let w := spinCorrelation ν
        let β := Real.sqrt (density ν m)
        Factors G B (.inl u) (.inl v) 1 (β^2) S z w K δ ∧
        1 / β^2 * G.corrIn B (.inl u) (.inl v) ≤ 2*K^3 ∧
        ∀ j : Fin N, ∀ x ∈ S j,
          1 / β^2 * G.corrIn B (.inl u) (.inl v) - (2*K^2+K)*δ ≤
          (1 * G.corrIn B (.inl u) (z x) / w x) * (G.corrIn B (z x) (.inl v) / β^2) := by
  filter_upwards [l.referenceBox he] with L b
  intro u v hu hv hv' h k hh hk'
  have hr := l.ordinary_profile hc he he' hk hd b u.property v.property hu hv hv'
  have eu : atSite L u.val = u := Subtype.ext (atSite_val u.property)
  have ev : atSite L v.val = v := Subtype.ext (atSite_val v.property)
  have hp := density_pos ν l.outer_pos
  dsimp only
  simp only [Factors, ordinary_free, Real.sq_sqrt hp.le, one_mul, one_div, inv_mul_eq_div]
  simp only [freePair, eu, ev] at hr
  exact hr

end UniqueCFT.Fusion
end
