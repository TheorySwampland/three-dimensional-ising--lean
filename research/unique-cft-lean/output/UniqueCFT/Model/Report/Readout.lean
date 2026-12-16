module

public import UniqueCFT.Model.Report.Grid
public import UniqueCFT.Model.OrbitLaw
import IsingI.Moments
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.Linarith

/-! A compact magnetic test gives a continuous observation on limiting
profiles. Its values at late physical meshes are uniformly close to
that observation. The table prediction realizes it at a bounded shift
of time for every sufficiently large fixed window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D Selection
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {r R ε : ℝ} {f : RealTest} {F : LawProfile → ℝ}

/-- Interpolate only on the cluster set, where Hermite profiles have a
continuous inverse to the weak law. -/
def ReadsCosine (ν : CriticalState) (p : NormalizationTest) (f : RealTest)
    (F : LawProfile → ℝ) : Prop :=
  Continuous F ∧ ∀ μ ∈ magneticLimitSet ν p, F (lawProfile μ) = fieldCosine μ f

theorem exists_cosine_reading (ν : CriticalState) (p : NormalizationTest) (f : RealTest) :
    ∃ F : LawProfile → ℝ, ReadsCosine ν p f F := by
  let e := magneticProfileHomeomorph ν p
  let g : C(↥(clusterSet (magneticOrbit ν p)), ℝ) :=
    ⟨fun y => fieldCosine (e.symm y).val f,
      (continuous_fieldCosine f).comp (continuous_subtypeVal.comp e.symm.continuous)⟩
  have hc := (magneticOrbit_compactTail ν p).cluster_compact.isClosed
  obtain ⟨F,hF⟩ := g.exists_extension' hc.isClosedEmbedding_subtypeVal
  refine ⟨F,F.continuous,?_⟩
  intro μ hμ
  have he := congrFun hF (e ⟨μ,hμ⟩)
  change F (lawProfile μ) = fieldCosine (e.symm (e ⟨μ,hμ⟩)).val f at he
  rwa [e.symm_apply_apply] at he

theorem ReadsCosine.tail (h : ReadsCosine ν p f F) :
    Tendsto (fun t => dist (F (magneticOrbit ν p t))
      (fieldCosine (normalizedFieldLaw ν p (Real.exp (-t))) f)) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro t ht
  obtain ⟨i,μ,_,hμ⟩ := IsingI.exists_weakly_convergent_subsequence ν p _
    (vanishingMesh_of_time ht)
  have hx := (h.1.tendsto _).comp ((continuous_lawProfile.tendsto μ).comp hμ.2)
  have hy := (continuous_fieldCosine f).tendsto μ |>.comp hμ.2
  have hd := hx.dist hy
  rw [h.2 μ ⟨_,hμ⟩,dist_self] at hd
  exact ⟨i,hd⟩

theorem Orbit.readout (O : Orbit P s n) (hn : 1 < n)
    (hR : R < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 R)
    (hr : r < 1/2) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r)
    (hF : ReadsCosine ν p f F) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ V : Set LawProfile,
      ReadsAtScale (O.grid hn) (magneticOrbit ν p) V
        (fun i k => O.signal m f (i+k)) F ε := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hF.tail.eventually_le_const (half_pos he))
  filter_upwards [P.cosine_uniform hR hp hr hf (half_pos he),eventually_gt_atTop 0]
    with m hm hm' V
  refine ⟨|Real.log m|,T - Real.log m,0,?_⟩
  intro i k ht _ _
  let t := (O.grid hn).time (i+k) + Real.log m
  have htt : T ≤ t := by
    have hu : (O.grid hn).time i ≤ (O.grid hn).time (i+k) := (O.grid hn).time_le_shift i k
    unfold t
    linarith only [ht,hu]
  refine ⟨t,?_,?_⟩
  · rw [shift_eq,show t - (O.grid hn).time (i+k) = Real.log m by unfold t; ring]
  · apply (dist_triangle _ (fieldCosine (normalizedFieldLaw ν p (Real.exp (-t))) f) _).trans
    apply le_trans _ (add_halves ε).le
    refine add_le_add (hT _ htt) ?_
    have ha : Real.exp (-t) = ((scale s n (i+k)*m:ℕ):ℝ)⁻¹ := by
      unfold t
      rw [neg_add,Real.exp_add,mesh_time,Real.exp_neg,Real.exp_log (by positivity),
        mesh,Nat.cast_mul,mul_inv]
    rw [ha,dist_comm,Real.dist_eq]
    exact hm _ (O.state (i+k))

end UniqueCFT.Report
end
