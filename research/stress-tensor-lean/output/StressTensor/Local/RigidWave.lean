module

public import StressTensor.Local.Frequency
public import StressTensor.Local.RigidReading
public import StressTensor.Local.Rotated.Sample
public import StressTensor.Primary.Rotation.Gain

/-! A local score in the reflected observation cube. Its padding lives
on a larger physical box than the ordinary score. Both are tested on
the same frozen Fourier vector. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.RigidWave

open Filter MeasureTheory ProbabilityTheory QFTModel.Ising3D QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Radial UniqueCFT.Observation UniqueCFT.Observation.Mixture
open StressTensor.Affine (prior signal strength velocity direction)
open Grid (Box siteLift)
open RigidSchedule (first last reference left right)
open scoped Topology RealInnerProductSpace

variable {M L : ℕ} {s : ℕ → ℕ}

def localScore (s : ℕ → ℕ) (ν : CriticalState) (u : Point 2) {M L : ℕ}
    (hML : 2*M < L) (A : Tensor) : Schedule.Observable s (4*L) :=
  fun n => Affine.score ν (Rotated.inner u M (s n)) (strength ν (s n)) (velocity A 0) 0 ∘
    readProjection (embed (Rotated.padding u (s n) hML))

theorem pure_bound (ν : CriticalState) (u : Point 2) (hM : 0 < M) (hML : 2*M < L)
    (hs : Tendsto s atTop atTop) (A : Tensor) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      L2Bound (Schedule.pure s (4*L) n) (localScore s ν u hML A n) C := by
  obtain ⟨C,hC,h⟩ := Primary.Rotation.both ν (by omega : 0 < 2*M) A 0
  refine ⟨C,hC,?_⟩
  filter_upwards [hs.eventually h] with n hn
  exact (hn _ (Rotated.inner_subset u (s n) M)).1.comp
    (measurePreserving_readProjection (embed (Rotated.padding u (s n) hML)))

theorem embed_trans {D T W : Finset Site} (h : D ⊆ T) (k : T ⊆ W) (x : Affine.Space D) :
    embed k (embed h x) = embed (h.trans k) x := by
  ext i
  by_cases hi : i.val ∈ T
  · simp only [embed_apply,extension,dite_eq_left hi]
  have hn : i.val ∉ D := mt (@h _) hi
  simp only [embed_apply,extension,dite_eq_right hi,dite_eq_right hn]

theorem sensor_eq (u : Point 2) (hML : 2*M < L) (k : ℕ)
    (x : Affine.Space (Rotated.inner u M k)) :
    (Grid.Rigid.turn (householder_orthogonal u) 0)
      (siteLift k (4*L) (embed (Rotated.padding u k hML) x)) = Rotated.sensor u M k x := by
  have he := embed_trans (Rotated.inner_subset u k M) (box_subset k (by omega : 2*M ≤ 4*L)) x
  rw [← he, lift_embed _ (by omega : 2*M ≤ 4*L)]
  rfl

theorem project_cross (s : ℕ → ℕ) (u : Point 2) (hML : 2*M < L) (m n : ℕ)
    (v : Schedule.Space s (2*L) m) :
    readProjection ((right s (2*L) (4*L) (householder_orthogonal u) m n).comp
      (embed (Rotated.padding u (s n) hML)))
      (left s (2*L) (4*L) (householder_orthogonal u) m n v) =
      project (Rotated.sensor u M (s n)) (siteLift (s m) (2*L) v) := by
  apply ext_inner_right ℝ
  intro x
  rw [readProjection_inner_left,project_inner]
  change ⟪siteLift (s m) (2*L) v,(Grid.Rigid.turn (householder_orthogonal u) 0)
    (siteLift (s n) (4*L) (embed (Rotated.padding u (s n) hML) x))⟫ = _
  rw [sensor_eq u hML]

theorem mode_common (ν : CriticalState) (s : ℕ → ℕ) (u : Point 2)
    (hML : 2*M < L) (A : Tensor) (m n : ℕ) (v : Schedule.Space s (2*L) m) (a : ℝ) :
    (∫ y, (localScore s ν u hML A n (last s (2*L) (4*L) (householder_orthogonal u) m n y) *
        Schedule.masked s (4*L) ν (Rotated.inner u M ∘ s) n
          (last s (2*L) (4*L) (householder_orthogonal u) m n y)) *
        Real.cos (⟪first s (2*L) (4*L) (householder_orthogonal u) m n y,v⟫ + a)
          ∂reference s (2*L) (4*L) (householder_orthogonal u) m n) =
    let D := Rotated.inner u M (s n)
    let w := project (Rotated.sensor u M (s n)) (siteLift (s m) (2*L) v)
    Real.exp ((‖w‖^2 - ‖v‖^2) / 2) *
      mode (reportLaw (prior ν D) (signal D (strength ν (s n))))
        (Affine.score ν D (strength ν (s n)) (velocity A 0) 0) a w := by
  let D := Rotated.inner u M (s n)
  let W := right s (2*L) (4*L) (householder_orthogonal u) m n
  have he := mode_projected (W.comp (embed (Rotated.padding u (s n) hML)))
    (prior ν D) (signal D (strength ν (s n)))
    (direction D (strength ν (s n)) (velocity A 0) 0)
    (Affine.prior_nonneg ν D) (Affine.prior_total ν D)
    (left s (2*L) (4*L) (householder_orthogonal u) m n v) a
  unfold W at he
  rw [project_cross s u hML m n v, LinearIsometry.norm_map] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have ht : Schedule.masked s (4*L) ν (Rotated.inner u M ∘ s) n
      (last s (2*L) (4*L) (householder_orthogonal u) m n y) =
      density (prior ν D) (signal D (strength ν (s n)))
        (readProjection (embed (Rotated.padding u (s n) hML))
          (last s (2*L) (4*L) (householder_orthogonal u) m n y)) :=
    (Schedule.padded_density ν (s n) (Rotated.padding u (s n) hML) _).symm
  dsimp only
  rw [ht]
  simp only [localScore, Function.comp_apply, first, last, readProjection_inner_left,read_read]
  rfl

end StressTensor.Local.RigidWave
end
