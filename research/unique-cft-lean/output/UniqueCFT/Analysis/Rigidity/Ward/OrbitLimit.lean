module

public import UniqueCFT.Analysis.Rigidity.Ward.FiniteDerivative
public import UniqueCFT.Analysis.Rigidity.Ward.Correct
public import UniqueCFT.Analysis.Rigidity.Ward.Trajectory

/-! Transfer the directional identity from regularized values to
the coefficient derivative without differentiating small remainders.
The velocity is integrated locally, so at every nearby time the same
Ward identity can be used at the moving configuration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Filter Set
open Profile (Config)
open scoped Topology

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : E →L[ℝ] E} {K : Kernel ι E V} {x : Config ι} {Y : Velocity}
    {T : Set (Config ι)} {G R : ℕ → Kernel ι E V}

theorem FinitePart.orbit (hT : IsCompact T) (hx : T ∈ 𝓝 x)
    (hg : ∀ v, FinitePart T (fun y n => G n y v) (fun y => K y v))
    (hr : ∀ v, FinitePart T (fun y n => R n y v) 0)
    (hd : ∀ᶠ n : ℕ in atTop, ∀ (X : ℝ → Config ι) (t : ℝ), X t ∈ T →
      (∀ᶠ u in 𝓝 t, HasDerivAt X (Y.motion (X u)) u) →
      ∀ v, HasDerivAt (fun u => G n (X u) v) (Ward.drive Y A (G n) (X t) v - R n (X t) v) t)
    (hs : ∀ v, DifferentiableAt ℝ (fun y => K y v) x) : Holds Y A K x := by
  obtain ⟨X,h₀,hX⟩ := Y.trajectory x
  have h₁ : ∀ᶠ t in 𝓝 (0:ℝ), X t ∈ T :=
    hX.self_of_nhds.continuousAt.eventually (show ∀ᶠ y in 𝓝 (X 0), y ∈ T by rwa [h₀])
  obtain ⟨S,hS,hso,h0⟩ := mem_nhds_iff.mp (h₁.and (eventually_eventually_nhds.mpr hX))
  have hm : MapsTo X S T := fun t ht => (hS ht).1
  apply (holds_iff hs).mpr
  intro v
  have hv := (hg v).comp X hm
  have hb := ((FinitePart.drive hg hT Y A v).sub (hr v)).comp X hm
  rw [sub_zero] at hb
  have he := hv.deriv hb (by
    filter_upwards [hd] with n hn t ht
    exact hn X t (hm ht) (hS ht).2 v) hso h0
  have hy := hX.self_of_nhds
  rw [h₀] at hy
  have hu := (hs v).hasFDerivAt.comp_hasDerivAt_of_eq 0 hy h₀.symm
  simp only [Function.comp_apply,h₀] at he
  exact hu.unique he

variable {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {π δ : V →L[ℝ] W} {D : F →L[ℝ] F} {p : E →L[ℝ] F} {L : Kernel ι F W}

def coefficient (δ : V →L[ℝ] W) (K : Kernel ι E V) : Kernel ι E W :=
  fun y v => δ (K y v)

theorem lift_coefficient (hp : ∀ y, p (A y) = D (p y))
    (hsep : ∀ u v, π u = π v → δ u = δ v → u = v)
    (hπ : ∀ᶠ z in 𝓝 x, ∀ v, π (K z v) = L z (p ∘ v))
    (hs : ∀ v, DifferentiableAt ℝ (fun z => K z v) x)
    (hk : Holds Y D L x) (hd : Holds Y A (coefficient δ K) x) : Holds Y A K x := by
  have ht : Tendsto (fun t : ℝ => x+t • Y.motion x) (𝓝 0) (𝓝 x) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp)
  apply (holds_iff hs).mpr
  intro v
  have he := line_deriv (hs v) (Y.motion x)
  apply hsep
  · rw [drive_projection hp Y hπ.self_of_nhds]
    exact (π.hasFDerivAt.comp_hasDerivAt 0 he).unique
      ((hk (p ∘ v)).congr_of_eventuallyEq ((ht.eventually hπ).mono fun _ h => h _))
  have hv : δ (drive Y A K x v) = drive Y A (coefficient δ K) x v := by
    simp only [drive,coefficient,map_sum,map_sub,map_smul]
  rw [hv]
  exact (δ.hasFDerivAt.comp_hasDerivAt 0 he).unique (hd v)

end UniqueCFT.Rigidity.Ward
end
