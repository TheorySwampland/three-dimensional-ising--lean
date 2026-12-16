module

public import UniqueCFT.Lattice.Record.Screen
import UniqueCFT.Lattice.ExternalField.Separator

/-!
# Factorization by exchanging a shell interior

Take two complete records that agree on the screen at one endpoint.
Exchanging the corresponding interiors exchanges only the endpoint
patterns. This gives the same two-by-two minor identity for the physical
weights and their positive square roots.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT.Mixing Entropy
open scoped Classical

variable {n : ℕ} {k U V M E : Finset PlaneSite} {Z Y : Finset ↥(box n)}
    {L : Layout n k U V M} {B : Screen M E Z Y}
    {p : Pattern k} {m m' : Pattern M} {z z' : Pattern Z}
    {u u' : Pattern U} {v v' : Pattern V} {σ τ : BoxConfig n}

private theorem reverse_plane (L : Layout n k U V M) (σ : BoxConfig n) (m : Pattern M) :
    reverse n σ ∈ planeEvent n m ↔ σ ∈ planeEvent n m :=
  planeEvent_local L.middle_sub m _ _ fun i hi => congrArg σ ((foldedBox n 0).fixed i hi)

private theorem screen_agree (L : Layout n k U V M) (he : B.label m z = B.label m' z')
    (hσ : σ ∈ pairedEvent p m z z u v) (hτ : τ ∈ pairedEvent p m' z' z' u' v') :
    (∀ i ∈ planeBlock L.pins, σ i = τ i) ∧
    (∀ i ∈ B.support L, σ i = τ i) ∧
    (∀ i ∈ B.support L, reverse n σ i = reverse n τ i) := by
  have hs : σ ∈ planeEvent n p := hσ.1.1.1
  have ht : τ ∈ planeEvent n p := hτ.1.1.1
  rw [planeEvent_eq L.pins] at hs ht
  have h₁ := B.observed hσ.1.1.2.2 hσ.1.2
  have h₂ := B.observed hτ.1.1.2.2 hτ.1.2
  have h₃ := B.observed ((reverse_plane L σ m).mpr hσ.1.1.2.2) hσ.2
  have h₄ := B.observed ((reverse_plane L τ m').mpr hτ.1.1.2.2) hτ.2
  rw [he] at h₁ h₃
  exact ⟨fun _ hi => patternEvent_agree hs ht hi, fun _ hi => B.event_agree L h₁ h₂ hi,
    fun _ hi => B.event_agree L h₃ h₄ hi⟩

namespace ShellCut

variable (C : ShellCut L B)

include C in
theorem cut (he : B.label m z = B.label m' z')
    (hσ : σ ∈ pairedEvent p m z z u v) (hτ : τ ∈ pairedEvent p m' z' z' u' v') :
    Cut (boxJ n) C.region σ τ := by
  obtain ⟨hp, hs, hr⟩ := screen_agree L he hσ hτ
  intro i hi j hj
  by_cases hz : boxJ n i j = 0 ∧ boxJ n j i = 0
  · exact Or.inr (Or.inr hz)
  rcases C.crosses i hi j hj (by tauto) with h | h | h | h | h | h
  · exact Or.inl (hp i h)
  · exact Or.inl (hs i h)
  · apply Or.inl
    simpa only [reverse, Equiv.coe_fn_mk, Function.comp_apply, (foldedBox n 0).invol] using hr _ h
  · exact Or.inr (Or.inl (hp j h))
  · exact Or.inr (Or.inl (hs j h))
  · apply Or.inr
    apply Or.inl
    simpa only [reverse, Equiv.coe_fn_mk, Function.comp_apply, (foldedBox n 0).invol] using hr _ h

theorem splice_event (he : B.label m z = B.label m' z')
    (hσ : σ ∈ pairedEvent p m z z u v) (hτ : τ ∈ pairedEvent p m' z' z' u' v') :
    splice C.region σ τ ∈ pairedEvent p m z z u' v := by
  obtain ⟨hp, hs, hr⟩ := screen_agree L he hσ hτ
  have plane_splice {S : Finset PlaneSite} (hS : S ⊆ planeBox n) {x : Pattern S}
      (hx : σ ∈ planeEvent n x)
      (hc : ∀ i : ↥S, planeBlockSite hS i ∈ C.region →
        σ (planeBlockSite hS i) = τ (planeBlockSite hS i)) :
      splice C.region σ τ ∈ planeEvent n x := by
    rw [planeEvent_iff hS] at hx ⊢
    intro i
    by_cases hi : planeBlockSite hS i ∈ C.region
    · exact (splice_agree (hc i hi)).trans (hx i)
    · exact (splice_out hi _ _).trans (hx i)
  refine ⟨⟨⟨?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact plane_splice L.pins hσ.1.1.1 fun i _ =>
      hp _ (Finset.mem_map_of_mem _ (Finset.mem_univ i))
  · rw [planeEvent_iff L.left_sub]
    exact fun i => (splice_in (C.left i) _ _).trans
      ((planeEvent_iff L.left_sub _ _).mp hτ.1.1.2.1.1 i)
  · exact plane_splice L.right_sub hσ.1.1.2.1.2 fun i hi => (C.right i hi).elim
  · exact plane_splice L.middle_sub hσ.1.1.2.2 fun i hi => hs _ (C.middle i hi)
  · refine (patternEvent_local Z z _ σ ?_).mpr hσ.1.2
    intro i hi
    by_cases h : i ∈ C.region
    · exact splice_agree (hs i (C.top i hi h))
    · exact splice_out h _ _
  · refine (patternEvent_local Z z (reverse n (splice C.region σ τ)) (reverse n σ) ?_).mpr hσ.2
    intro i hi
    by_cases h : (foldedBox n 0).flip i ∈ C.region
    · exact splice_agree (hr i (C.top i hi ((C.reflected i).mp h)))
    · exact splice_out h _ _

include C in
theorem pairedMass_switch (he : B.label m z = B.label m' z') (p : Pattern k)
    (u u' : Pattern U) (v v' : Pattern V) :
    pairedMass L.pins p m z z u v * pairedMass L.pins p m' z' z' u' v' =
    pairedMass L.pins p m z z u' v * pairedMass L.pins p m' z' z' u v' := by
  have h := weightSum_exchange (J := boxJ n) 0 C.region
    (A := pairedEvent p m z z u v) (B := pairedEvent p m' z' z' u' v')
    (C := pairedEvent p m z z u' v) (D := pairedEvent p m' z' z' u v')
    (fun _ hs _ ht => ⟨C.splice_event he hs ht, C.splice_event he.symm ht hs⟩)
    (fun _ hs _ ht => ⟨C.splice_event he hs ht, C.splice_event he.symm ht hs⟩)
    (fun _ hs _ ht => C.cut he hs ht)
  rw [weightSum_congr _ (inferInstance : Fintype (BoxConfig n))] at h
  unfold pairedMass
  rw [div_mul_div_comm, div_mul_div_comm]
  exact congrArg (fun a => a / (planePinnedPartition L.pins p * planePinnedPartition L.pins p)) h

include C in
theorem amplitude_switch (hZ : Z ⊆ upper n) (he : B.label m z = B.label m' z')
    (p : Pattern k) (u u' : Pattern U) (v v' : Pattern V) :
    shellAmplitude L.pins p m z u v * shellAmplitude L.pins p m' z' u' v' =
    shellAmplitude L.pins p m z u' v * shellAmplitude L.pins p m' z' u v' := by
  have hs (m : Pattern M) (z : Pattern Z) (u : Pattern U) (v : Pattern V) :=
    (L.shellAmplitude_pos p m hZ z u v).le
  apply (sq_eq_sq₀ (mul_nonneg (hs _ _ _ _) (hs _ _ _ _))
    (mul_nonneg (hs _ _ _ _) (hs _ _ _ _))).mp
  rw [mul_pow, mul_pow]
  simp only [sq, L.shellAmplitude_mul p _ hZ]
  exact C.pairedMass_switch he p u u' v v'

end ShellCut
end UniqueCFT.Record
end
