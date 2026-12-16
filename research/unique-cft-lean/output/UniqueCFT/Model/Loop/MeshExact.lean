module

public import UniqueCFT.Lattice.Collar.Mesh
public import UniqueCFT.Model.Loop.Contract
public import UniqueCFT.Model.Loop.Fill
public import UniqueCFT.Model.Loop.Group
public import UniqueCFT.Conformal.Modular.Table.Jump
import UniqueCFT.Conformal.FiniteChain.GNS

/-! At every continuity radius of the auxiliary disks the filled
union with the fixed conditioning disk is exact. Only the fixed disk
requires contraction. The auxiliary disks can be enlarged separately
before taking the right intersection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum Geometry.Collar.Probe Geometry.Wedge
open Modular.Table Filter Set Metric Narrow
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α r s : ℝ} {P Q : Set ℂ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    (h : FixedArmLimit hμ hR α t)

include h

private theorem mesh_exact (hr : 0 < r) (hp : P.Finite)
    (hc : RightRegular (fun u => planeNet (completedGround hμ hR).net (ball 0 r ∪ mesh P u)) s) :
    Curve.Exact (planeNet (completedGround hμ hR).net) (ball 0 r ∪ mesh P s) := by
  obtain ⟨_,hs⟩ := h.scale
  apply hc.2
  rintro _ ⟨u,hu,rfl⟩
  have hv : IsOpen (ball (0:ℂ) r ∪ mesh P u) := isOpen_ball.union (open_mesh P u)
  have ht := (isBounded_ball (x := (0:ℂ)) (r := r)).union (bounded_mesh hp s)
  have hi := Curve.contract_inside 0 (bounded_mesh hp s) (open_mesh P u) (mesh_strict hp hu)
  apply (GNS.contraction_limit hR hs 0).closed
  filter_upwards [Curve.Inset.disk (c := (0:ℂ)) hr,hi,
    (eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with q hq hy hq'
  let f := fun z : ℂ => q • z - (q-1) • (0:ℂ)
  have ho : IsOpen (f ⁻¹' (ball 0 r ∪ mesh P u)) := hv.preimage (by unfold f; fun_prop)
  have he : closure (ball (0:ℂ) r ∪ mesh P s) ⊆ f ⁻¹' (ball 0 r ∪ mesh P u) := by
    rw [closure_union]
    exact union_subset (fun z hz => Or.inl (hq z hz)) (fun z hz => Or.inr (hy z hz))
  have hn := ((nonempty_ball.mpr hr).mono (subset_union_left.trans (subset_closure.trans he)))
  exact (conjugate_mono _ (GNS.completed_buffer hμ hR ht ho hn he)).trans_eq
    (GNS.contraction_on_open hμ hR hs 0 hq' hv)

theorem patch_exception (hr : 0 < r) (hp : P.Finite) :
    {s : ℝ | ¬ Curve.Exact (planeNet (completedGround hμ hR).net)
      (ball 0 r ∪ patch r P s)}.Countable := by
  have hm : Monotone (fun u => planeNet (completedGround hμ hR).net (ball 0 r ∪ mesh P u)) :=
    fun _ _ huv => (GNS.completed_local hμ hR).isotone
      (union_subset_union Subset.rfl (mesh_mono P huv))
  apply (countable_jump hm).mono
  intro s hn hs
  apply hn
  refine GNS.exact_fill hμ hR (isOpen_ball.union (open_patch r P s))
    (isOpen_ball.union (open_mesh P s)) (union_subset_union Subset.rfl sdiff_subset)
    (h.mesh_exact hr hp hs) ((CurveCover.sphere 0 r).mono ?_)
  rintro z ⟨hz,hz'⟩
  have hx := hz.resolve_left (fun h => hz' (.inl h))
  exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp (by
    by_contra he
    exact hz' (Or.inr ⟨hx,he⟩))) (le_of_not_gt fun he => hz' (Or.inl (mem_ball.mpr he))))

theorem patch_exceptions (hr : 0 < r) (hp : P.Finite) (hq : Q.Finite) :
    {s : ℝ | ¬ Curve.ExactUnions (planeNet (completedGround hμ hR).net)
      (ball 0 r) (patch r P s) (patch r Q s)}.Countable := by
  apply ((h.patch_exception hr hp).union
    ((h.patch_exception hr hq).union (h.patch_exception hr (hp.union hq)))).mono
  intro s hs
  by_contra hn
  apply hs
  refine ⟨h.exact_inset isOpen_ball isBounded_ball (nonempty_ball.mpr hr)
    (Curve.Inset.disk hr),by_contra fun e => hn (.inl e),by_contra fun e => hn (.inr (.inl e)),?_⟩
  rw [union_assoc,← patch_union]
  exact by_contra fun e => hn (.inr (.inr e))

end UniqueCFT.FixedArmLimit
end
