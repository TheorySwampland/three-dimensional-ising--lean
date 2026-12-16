module

public import UniqueCFT.Conformal.Domain.HeatTail

/-! A single sequence in a prescribed common domain for an arbitrary
finite list of modular generators. Heat regularization is performed
before removing the local operator truncation. The graph closure then
takes the two limits in their required order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {U : OneParameterUnitaryGroup E} {S : Heat U}
variable {v : ℕ → E} {x : E} {G : E → E}

/-- Two limits for a generator. Each member of a family can have
different tail constants and different cutoff projections. -/
structure HeatGraph (S : Heat U) (G : E → E) (v : ℕ → E) (x : E) : Prop where
  regular : ∀ t ∈ Ioc (0 : ℝ) 1,
    Tendsto (fun j => G (S.T t (v j))) atTop (𝓝 (G (S.T t x)))
  boundary : Tendsto (fun t => G (S.T t x)) (𝓝[>] 0) (𝓝 (G x))

theorem heatGraph_of_tail {M : ModularAction E} {P : Resolution M} {B c : ℝ}
    (hv : Tendsto v atTop (𝓝 x)) (hx : SmoothVector U x)
    (hB : 0 ≤ B) (hc : 0 < c) (ht : ∀ᶠ j in atTop, HeatTail P S (v j) B c) :
    HeatGraph S M.J v x := by
  constructor
  · intro t ht'
    exact Resolution.tendsto_generator (((S.T t).continuous.tendsto x).comp hv)
      (ht.mono fun _ hj => hj.fixed hB hc ht')
  · have ht' := HeatTail.of_tendsto hv ht
    refine Resolution.tendsto_generator (S.tendsto_zero hx.mem) (P := P)
      (A := ‖x‖ + (62 * B * heatCost c + ‖(velocity U)^[5] x‖)) ?_
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num) :
        ∀ᶠ t in 𝓝 (0 : ℝ), t < 1/2).filter_mono nhdsWithin_le_nhds] with t h₀ h₁
    exact ht'.uniform hx hB hc ⟨h₀, h₁.le⟩

variable {ι : Type*} [Finite ι]

/-- Simultaneous graph convergence with known limits. The common domain
only needs to contain the positive-time local approximants. -/
theorem joint_convergence (D : Submodule ℂ E) (G : ι → E → E)
    (hv : Tendsto v atTop (𝓝 x)) (hx : x ∈ U.generatorDomain)
    (hd : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ᶠ j in atTop, S.T t (v j) ∈ D)
    (hg : ∀ i, HeatGraph S (G i) v x) :
    ∃ ξ : ℕ → D, Tendsto (fun n => (ξ n).val) atTop (𝓝 x) ∧
      ∀ i, Tendsto (fun n => G i (ξ n).val) atTop (𝓝 (G i x)) := by
  let row := fun z : E => (z, fun i => G i z)
  let C := closure (row '' (D : Set E))
  have ht (t : ℝ) (h : t ∈ Ioc (0 : ℝ) 1) : row (S.T t x) ∈ C := by
    have hu : Tendsto (fun j => row (S.T t (v j))) atTop (𝓝 (row (S.T t x))) :=
      (((S.T t).continuous.tendsto x).comp hv).prodMk_nhds
        (tendsto_pi_nhds.mpr fun i => (hg i).regular t h)
    exact isClosed_closure.mem_of_tendsto hu
      ((hd t h).mono fun _ hj => subset_closure ⟨_, hj, rfl⟩)
  have he : Tendsto (fun t => row (S.T t x)) (𝓝[>] 0) (𝓝 (row x)) :=
    (S.tendsto_zero hx).prodMk_nhds (tendsto_pi_nhds.mpr fun i => (hg i).boundary)
  have hC : row x ∈ C := by
    apply isClosed_closure.mem_of_tendsto he
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num) :
        ∀ᶠ t in 𝓝 (0 : ℝ), t < 1).filter_mono nhdsWithin_le_nhds] with t h₀ h₁
    exact ht t ⟨h₀, h₁.le⟩
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.mp hC
  choose u hu hu' using hp
  rw [← show (fun n => row (u n)) = p from funext hu'] at hlim
  exact ⟨fun n => ⟨u n, hu n⟩, hlim.fst_nhds, tendsto_pi_nhds.mp hlim.snd_nhds⟩

theorem joint_approximation (D : Submodule ℂ E) (G : ι → E → E)
    (hv : Tendsto v atTop (𝓝 x)) (hx : x ∈ U.generatorDomain)
    (hd : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ᶠ j in atTop, S.T t (v j) ∈ D)
    (hg : ∀ i, HeatGraph S (G i) v x) :
    ∃ ξ : ℕ → D, Tendsto (fun n => (ξ n).val) atTop (𝓝 x) ∧
      ∀ i, CauchySeq (fun n => G i (ξ n).val) := by
  obtain ⟨ξ, hξ, hG⟩ := joint_convergence D G hv hx hd hg
  exact ⟨ξ, hξ, fun i => (hG i).cauchySeq⟩

end UniqueCFT.Diamond.Domain
end
