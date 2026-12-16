module

public import UniqueCFT.Conformal.Diamond.CompletedProbe
public import UniqueCFT.Conformal.Domain.JointAlgebra

/-! Removing both the bounded-observable approximation and the
imaginary-time shift in the generator identity. The closed graph
used at each limit is the one for the future cone. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open Filter Set
open scoped Topology

namespace Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {S : Heat U} {M : ModularAction E}
    {P Q : E → E} {x : E} {v : ℕ → E}

/-- Graph convergence of two generators passes their difference
to the limit whenever it represents a third, closed generator. -/
theorem HeatGraph.pass_difference (hp : HeatGraph S P v x) (hq : HeatGraph S Q v x)
    (hm : M.GroupLaw) (hv : Tendsto v atTop (𝓝 x)) (hx : x ∈ U.generatorDomain)
    (hd : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ j,
      HasDerivAt (fun u => M.V u (S.T t (v j))) (P (S.T t (v j)) - Q (S.T t (v j))) 0) :
    HasDerivAt (fun u => M.V u x) (P x - Q x) 0 := by
  apply hm.closed (S.tendsto_zero hx) (hp.boundary.sub hq.boundary)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with t ht ht'
  have h : t ∈ Ioc (0 : ℝ) 1 := ⟨ht,le_of_lt ht'⟩
  exact hm.closed (((S.T t).continuous.tendsto x).comp hv)
    ((hp.regular t h).sub (hq.regular t h)) (Eventually.of_forall (hd t h))

end Domain

namespace Future

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Modular Domain GNS.Spectrum

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {hμ : IsSubsequentialScalingLimit ν p mesh μ}
    {hR : IsWightmanReconstruction μ R} {L ρ B : ℝ} {hL : 0 ≤ L}
    (h : CompletedHeights hμ hR hL ρ)
    (hρ : 0 < ρ) (hr : 2*ρ ≤ L)
    (hc : Cyclic (whole hμ hR).commutant (GNS.vacuum R))
    (hB : L < 2*B) {x : GNS.space R}

include h hρ hr

theorem CompletedHeights.derivative_of_sequence
    {A : ℕ → GNS.space R →L[ℂ] GNS.space R}
    (ha : ∀ j, A j ∈ completed hμ hR (-ρ) (2*ρ))
    (hv : Tendsto (fun j => A j (GNS.vacuum R)) atTop (𝓝 x))
    (hb : ∃ C : ℝ, ∀ᶠ j in atTop, ‖star (A j) (GNS.vacuum R)‖ ≤ C)
    (hy : SmoothVector (GNS.timeGroup R time) x) :
    HasDerivAt (fun t => (wholeGroup hμ hR hc).U t x)
      (Complex.I • (completedLine hμ hR hL).difference hB x) 0 := by
  let W := LocalAlgebra.ofCyclic _ (whole_cyclic hμ hR) hc
  let k T := completed_standardAt hμ hR T (hL.trans_lt hB)
  let N (T : ℝ) := LocalAlgebra.ofCyclic _ (k T).1 (k T).2
  have hg (T : ℝ) : HeatGraph (timeHeat R) (N T).action.J
      (fun j => A j (GNS.vacuum R)) x := by
    apply (N T).heatGraph (G := Axes.heatTube R) _ hy hv hb
    exact Fits.realBoxes (V := N T) (completed_fits hμ hR T (hr.trans_lt hB))
      (completed_fits_dual hμ hR T (2*B) ρ) ha
  have he (z : GNS.space R) :
      Complex.I • (completedLine hμ hR hL).difference hB z =
        (N (B/2-B)).action.J z - (N (-B/2-B)).action.J z := by
    rw [LongLine.difference, smul_sub, energy, energy,
      smul_inv_smul₀ Complex.I_ne_zero, smul_inv_smul₀ Complex.I_ne_zero]
    rfl
  rw [he]
  refine (hg (B/2-B)).pass_difference (hg (-B/2-B)) W.group hv hy.mem ?_
  intro t ht j
  rw [← he]
  exact h.interior hρ hr hc ht B hB _ ⟨A j,ha j,rfl⟩

/-- Real local space suffices, with no norm bound on the operators
approximating the localized vector. -/
theorem CompletedHeights.local_derivative
    (hx : x ∈ localSpace (completed hμ hR (-ρ) (2*ρ)) (GNS.vacuum R))
    (hy : SmoothVector (GNS.timeGroup R time) x) :
    HasDerivAt (fun t => (wholeGroup hμ hR hc).U t x)
      (Complex.I • (completedLine hμ hR hL).difference hB x) 0 := by
  obtain ⟨A,ha,hs,hv⟩ := realOrbit_approx hx
  refine h.derivative_of_sequence hρ hr hc hB ha hv ⟨‖x‖+1,?_⟩ hy
  filter_upwards [hv.norm.eventually_le_const (lt_add_one ‖x‖)] with j hj
  rwa [(hs j).star_eq]

end Future
end UniqueCFT.Diamond
end
