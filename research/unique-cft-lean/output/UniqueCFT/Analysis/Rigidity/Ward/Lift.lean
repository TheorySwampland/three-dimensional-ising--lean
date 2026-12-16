module

public import UniqueCFT.Analysis.Rigidity.Ward.Insert

/-! One step of Ward induction between two successive arc orders.
The projection and the derivative of a coefficient jointly separate
it. The commutator contribution in the kernel response cancels the
one-slot obstruction before invoking this separation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config place separation)
open Filter
open scoped Topology

variable {ι E F V W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : E →L[ℝ] E} {D S : F →L[ℝ] F} {p Q : E →L[ℝ] F}
    {π δ : V →L[ℝ] W} {Y : Velocity} {x : Config ι}
    {K : Kernel ι E V} {G I : Kernel ι F W}

def Sourced (Y : Velocity) (D S : F →L[ℝ] F) (G I : Kernel ι F W) (x : Config ι) : Prop :=
  ∀ v, HasDerivAt (fun t : ℝ => I (x+t • Y.motion x) v)
    (drive Y D I x v + source Y S G x v) 0

theorem drive_projection (hp : ∀ y, p (A y) = D (p y)) (Y : Velocity)
    (hπ : ∀ v, π (K x v) = G x (p ∘ v)) (v : ι → E) :
    π (drive Y A K x v) = drive Y D G x (p ∘ v) := by
  simp only [drive,map_sum,map_smul,map_sub,hπ,slot_map hp]

theorem drive_derivative (hp : ∀ y, p (A y) = D (p y))
    (hq : ∀ y, Q (A y) = D (Q y) + S (p y)) (hG : Slots G x)
    (hδ : ∀ v, δ (K x v) = response p Q G I x v) (Y : Velocity) (v : ι → E) :
    δ (drive Y A K x v) =
      (drive Y D I x (p ∘ v) + source Y S G x (p ∘ v)) +
        ∑ j, drive Y D G x (insert p Q v j) := by
  rw [← hG.drive_response hp hq]
  simp only [drive,map_sum,map_smul,map_sub,hδ]

theorem response_deriv (hp : ∀ y, p (A y) = D (p y))
    (hq : ∀ y, Q (A y) = D (Q y) + S (p y)) (hG : Slots G x)
    (hδ : ∀ v, δ (K x v) = response p Q G I x v)
    (hk : Holds Y D G x) (hi : Sourced Y D S G I x) (v : ι → E) :
    HasDerivAt (fun t : ℝ => response p Q G I (x+t • Y.motion x) v)
      (δ (drive Y A K x v)) 0 := by
  rw [drive_derivative hp hq hG hδ]
  exact (hi (p ∘ v)).add (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    hk (insert p Q v j))

theorem lift_holds
    (hp : ∀ y, p (A y) = D (p y)) (hq : ∀ y, Q (A y) = D (Q y) + S (p y))
    (hsep : ∀ u v, π u = π v → δ u = δ v → u = v)
    (hπ : ∀ᶠ z in 𝓝 x, ∀ v, π (K z v) = G z (p ∘ v))
    (hδ : ∀ᶠ z in 𝓝 x, ∀ v, δ (K z v) = response p Q G I z v)
    (hs : ∀ v, DifferentiableAt ℝ (fun z => K z v) x)
    (hG : Slots G x) (hk : Holds Y D G x) (hi : Sourced Y D S G I x) :
    Holds Y A K x := by
  have ht : Tendsto (fun t : ℝ => x+t • Y.motion x) (𝓝 0) (𝓝 x) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp)
  apply (holds_iff hs).mpr
  intro v
  have hd := line_deriv (hs v) (Y.motion x)
  apply hsep
  · rw [drive_projection hp Y hπ.self_of_nhds]
    exact (π.hasFDerivAt.comp_hasDerivAt 0 hd).unique
      ((hk (p ∘ v)).congr_of_eventuallyEq ((ht.eventually hπ).mono fun _ h => h _))
  exact (δ.hasFDerivAt.comp_hasDerivAt 0 hd).unique
    ((response_deriv hp hq hG hδ.self_of_nhds hk hi v).congr_of_eventuallyEq
      ((ht.eventually hδ).mono fun _ h => h _))

end UniqueCFT.Rigidity.Ward
end
