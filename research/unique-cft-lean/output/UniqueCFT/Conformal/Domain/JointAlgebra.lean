module

public import UniqueCFT.Conformal.Domain.Joint
public import UniqueCFT.Conformal.Domain.LocalAlgebra
public import UniqueCFT.Conformal.Modular.Tomita

/-! Simultaneous approximation for finitely many genuine modular
generators. The two real boxes can be chosen separately for every
region and no covariance of the modular actions is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter Set UniqueCFT.Modular
open scoped Topology Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {Ω x : E} {U : OneParameterUnitaryGroup E} {S : Heat U} {G : Tube S 1}
variable {A : ℕ → E →L[ℂ] E}

namespace LocalAlgebra

/-- The two cyclicity hypotheses suffice to construct this local action. -/
def ofCyclic (M : VonNeumannAlgebra E) (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) :
    LocalAlgebra Ω := ⟨M, h, h', automorphism h h'⟩

variable (N : LocalAlgebra Ω)

/-- Localization and spacelike localization for the translated
bounded approximants, with common widths for the two boxes. -/
def RealBoxes (G : Tube S 1) (A : ℕ → E →L[ℂ] E) : Prop :=
  ∃ d L : ℝ, 0 < d ∧ 0 < L ∧ ∀ᶠ j in atTop,
    EdgeBox (vacuumPairs N.algebra Ω) (G.orbit (A j Ω) 0) (G.orbit (star (A j) Ω) 0) d L ∧
    EdgeBox (vacuumPairs N.algebra.commutant Ω) (G.orbit (A j Ω) 0)
      (G.orbit (star (A j) Ω) 0) d L

theorem heatGraph (hbox : N.RealBoxes G A) (hx : SmoothVector U x)
    (hv : Tendsto (fun j => A j Ω) atTop (𝓝 x))
    (hb : ∃ B : ℝ, ∀ᶠ j in atTop, ‖star (A j) Ω‖ ≤ B) :
    HeatGraph S N.action.J (fun j => A j Ω) x := by
  obtain ⟨d, L, hd, hL, hbox'⟩ := hbox
  obtain ⟨B, hB⟩ := hb
  let C := max (‖x‖ + 1) B
  have hC : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  let Q := localSplit N.cyclic N.dual N.stable
  have hm : EdgeBound Q.minus (vacuumPairs N.algebra Ω) := local_edge N.cyclic N.dual
  have hp : EdgeBound Q.plus (vacuumPairs N.algebra.commutant Ω) := commutant_edge N.cyclic N.dual
  unfold action
  refine heatGraph_of_tail (P := localResolution N.cyclic N.dual N.stable) hv hx hC
    (mul_pos Real.pi_pos (pow_pos (intervalRate_pos hd hL) 3)) ?_
  filter_upwards [hv.norm.eventually_le_const (lt_add_one ‖x‖), hB, hbox'] with j hj hj' hl
  intro n t ht
  have hs₁ := G.bounded (hj.trans (le_max_left _ B)) 0
  have hs₂ := G.bounded (hj'.trans (le_max_right (‖x‖ + 1) _)) 0
  have hpos := hp.tube Q.plus_bound hs₁ hs₂ hl.2 hd hL ht.1 ht.2 n
  have hneg := hm.tube Q.minus_bound hs₁ hs₂ hl.1 hd hL ht.1 ht.2 n
  rw [Tube.orbit, G.diagonal t ht.1 ht.2, one_mul, one_mul, U.zero, one_apply_eq_self] at hpos hneg
  rw [Q.high_eq]
  exact (norm_add_le _ _).trans ((add_le_add hpos hneg).trans_eq (by unfold C; ring))

end LocalAlgebra

variable {ι : Type*} [Finite ι]

/-- A common sequence in a prescribed domain, converging in all the
modular graph norms at once. -/
theorem joint_modular (D : Submodule ℂ E) (N : ι → LocalAlgebra Ω)
    (hx : SmoothVector U x)
    (hv : Tendsto (fun j => A j Ω) atTop (𝓝 x))
    (hb : ∃ B : ℝ, ∀ᶠ j in atTop, ‖star (A j) Ω‖ ≤ B)
    (hd : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ᶠ j in atTop, S.T t (A j Ω) ∈ D)
    (hl : ∀ i, (N i).RealBoxes G A) :
    ∃ ξ : ℕ → D, Tendsto (fun n => (ξ n).val) atTop (𝓝 x) ∧
      ∀ i, Tendsto (fun n => (N i).action.J (ξ n).val) atTop (𝓝 ((N i).action.J x)) :=
  joint_convergence D (fun i => (N i).action.J) hv hx.mem hd
    (fun i => (N i).heatGraph (hl i) hx hv hb)

end UniqueCFT.Diamond.Domain
end
