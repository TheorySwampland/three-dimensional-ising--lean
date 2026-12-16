module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Topology.Instances.RealVectorSpace

/-! Extending linear readings from a patch by weak approximation.
Different scalar probes may have different approximating maps. No
global boundedness or topology on the vector of readings is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open Filter
open scoped Topology

variable {V E ι : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E]

/-- Scalar probes which distinguish all possible values of a reading. -/
def Separates (F : ι → E →ₗ[ℝ] ℝ) : Prop :=
  ∀ x y : E, (∀ i, F i x = F i y) → x = y

private def weakGraph (F : ι → E →ₗ[ℝ] ℝ) (T : ι → ℝ → V →ₗ[ℝ] ℝ) :
    Submodule ℝ (V × E) where
  carrier := {p | ∀ i, Tendsto (fun t => T i t p.1) atTop (𝓝 (F i p.2))}
  zero_mem' := by
    intro i
    simpa only [Prod.fst_zero, Prod.snd_zero, map_zero] using
      (tendsto_const_nhds (α := ℝ) (x := (0 : ℝ)) (f := atTop))
  add_mem' := by
    intro p q hp hq i
    simpa only [Prod.fst_add, Prod.snd_add, map_add] using (hp i).add (hq i)
  smul_mem' := by
    intro c p hp i
    simpa only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul] using
      (hp i).const_mul c

/-- A prescribed function on an arbitrary subset extends linearly if
each separating scalar probe has a pointwise linear approximation there.
The graph of all weak limits is a subspace projecting injectively to V. -/
theorem Separates.linear_extension {F : ι → E →ₗ[ℝ] ℝ} (hf : Separates F)
    {S : Set V} {q : V → E}
    (h : ∀ i, ∃ T : ℝ → V →ₗ[ℝ] ℝ, ∀ v ∈ S,
      Tendsto (fun t => T t v) atTop (𝓝 (F i (q v)))) :
    ∃ Q : V →ₗ[ℝ] E, ∀ v ∈ S, Q v = q v := by
  choose T ht using h
  let G := weakGraph F T
  let p := (LinearMap.fst ℝ V E).comp G.subtype
  let r := (LinearMap.snd ℝ V E).comp G.subtype
  have hi : Function.Injective p := by
    intro x y he
    change x.val.1 = y.val.1 at he
    refine Subtype.ext (Prod.ext he (hf _ _ fun i => ?_))
    have hx := x.property i
    rw [he] at hx
    exact tendsto_nhds_unique hx (y.property i)
  obtain ⟨g, hg⟩ := p.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨r.comp g, fun v hv => ?_⟩
  let w : G := ⟨(v, q v), fun i => ht i v hv⟩
  have hw : g (p w) = w := DFunLike.congr_fun hg w
  exact congrArg r hw

end UniqueCFT.Diamond
end
