module

public import UniqueCFT.Entropy.Isolated.Continuity
public import UniqueCFT.Entropy.Contact.Interior
import Mathlib.Topology.Compactness.SigmaCompact

/-! Passing from compactly contained windows to the full inclusion.
The larger exterior is read first through smaller exclusion regions.
Then internal matrices exhaust the actual probing region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open PulseWord.Algebra Sweep Filter Set
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {Y E A B : Set ℂ} {a c : ℝ}

def ExteriorFinite (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∀ X C : Set ℂ, IsOpen X → Bornology.IsBounded X → IsOpen C → C.Nonempty →
    closure X ⊆ C → FiniteInfo Ω (M X) (M C).commutant

/-- A common exhaustion containing the prescribed compact from the
first step, even if the compact is empty. -/
theorem open_exhaustion {C : Set ℂ} (ho : IsOpen B) (hn : B.Nonempty)
    (hk : IsCompact C) (hi : C ⊆ B) :
    ∃ U : ℕ → Set ℂ, Monotone U ∧ (∀ n, IsOpen (U n)) ∧ (⋃ n, U n) = B ∧
      (∀ n, (U n).Nonempty) ∧ (∀ n, C ⊆ U n) ∧ (∀ n, closure (U n) ⊆ B) := by
  have : LocallyCompactSpace B := ho.locallyCompactSpace
  let K := CompactExhaustion.choice B
  let V (n : ℕ) := Subtype.val '' interior (K n)
  have hv (n : ℕ) : IsOpen (V n) := ho.isOpenMap_subtypeVal _ isOpen_interior
  have hm : Monotone V := fun _ _ h => image_mono (interior_mono (K.subset h))
  have hb (n : ℕ) : closure (V n) ⊆ B := by
    have ht : IsCompact (Subtype.val '' K n) := (K.isCompact n).image continuous_subtypeVal
    apply (closure_minimal (image_mono interior_subset) ht.isClosed).trans
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hh : B ⊆ ⋃ n, V n := by
    intro x hx
    obtain ⟨n,hn⟩ := K.exists_mem ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨n+1,⟨x,hx⟩,K.subset_interior_succ n hn,rfl⟩
  obtain ⟨z,hz⟩ := hn
  obtain ⟨j,hj⟩ := (hk.insert z).elim_directed_cover V hv
    ((insert_subset hz hi).trans hh) hm.directed_le
  have hs (n : ℕ) := hj.trans (hm (Nat.le_add_left j n))
  refine ⟨fun n => V (n+j), fun _ _ h => hm (Nat.add_le_add_right h _),fun _ => hv _,?_,
    fun n => ⟨z,hs n (mem_insert _ _)⟩,fun n => (subset_insert _ _).trans (hs n),fun _ => hb _⟩
  exact Subset.antisymm (iUnion_subset fun n => subset_closure.trans (hb _))
    (hh.trans (iUnion_mono fun n => hm (Nat.le_add_right _ _)))

theorem remove_inner (v : Vacuum Ω) (hm : PlanarLocal M) (hg : OpenLimit M)
    (hfi : ExteriorFinite Ω M) (hy : IsOpen Y) (hb : Bornology.IsBounded Y)
    (ho : IsOpen B) (hn : B.Nonempty) (hi : closure Y ⊆ B)
    (h : ∀ B₁ : Set ℂ, IsOpen B₁ → B₁.Nonempty → closure Y ⊆ B₁ → closure B₁ ⊆ B →
      a - mutualInfo Ω (M Y) (M B₁).commutant ≤ c) :
    a - mutualInfo Ω (M Y) (M B).commutant ≤ c := by
  obtain ⟨U,hU,hu,he,hn',hi',hj⟩ := open_exhaustion ho hn hb.isCompact_closure hi
  have ht := hg.exterior_info hm.isotone v (hm.matrix _ hy hb) hU hu he
    (subset_closure.trans (hi' 0)) (hfi _ _ hy hb (hu 0) (hn' 0) (hi' 0))
  exact le_of_tendsto' (ht.const_sub a) fun n => h _ (hu n) (hn' n) (hi' n) (hj n)

theorem charge_of_interior [TopologicalSpace.SeparableSpace H]
    (v : Vacuum Ω) (hm : PlanarLocal M) (hc : CircleCover M 1)
    (hfi : ExteriorFinite Ω M) (he : IsOpen E) (hb : Bornology.IsBounded E)
    (ha : IsOpen A) (hne : A.Nonempty) (hi : E ⊆ A) (hj : A ⊆ B)
    (h : ∀ Y : Set ℂ, IsOpen Y → closure Y ⊆ E →
      mutualInfo Ω (M Y) (M A).commutant - mutualInfo Ω (M Y) (M B).commutant ≤ c) :
    chargeAt Ω (M B).commutant (M A).commutant (M E) ≤ ENNReal.ofReal c := by
  obtain ⟨p,hp⟩ := exists_probe_exhaustion he
  obtain ⟨S,hs,hS⟩ := hp.matrices hm hc he hb
  have hap := anti (hm.isotone hj)
  have hd : Apart (M A).commutant (M E) := anti (hm.isotone hi)
  apply le_of_tendsto' (Transfers.tendsto (v.recovery.single hS) hS hap hd)
  intro n
  have hy := hb.subset (hp.subset n)
  have hf := hfi _ _ (hp.open_set n) hy ha hne ((hp.inside n).trans hi)
  apply (change_le (hS.factor n) (hs n) Ω _ _).trans
  rw [hf.charge_inclusion v.unit v.recovery (hm.matrix _ (hp.open_set n) hy) hap
    (hd.mono le_rfl (hm.isotone (hp.subset n)))]
  exact ENNReal.ofReal_le_ofReal (h _ (hp.open_set n) (hp.inside n))

/-- The positive reading may use a smaller probe and the negative
reading a smaller exclusion region. Neither change requires boundary
continuity of the original geometric family. -/
theorem charge_of_nested [TopologicalSpace.SeparableSpace H]
    (v : Vacuum Ω) (hm : PlanarLocal M) (hc : CircleCover M 1)
    (hfi : ExteriorFinite Ω M) (hg : OpenLimit M)
    (he : IsOpen E) (hb : Bornology.IsBounded E)
    (ha : IsOpen A) (hne : A.Nonempty) (hi : E ⊆ A) (hj : A ⊆ B) (ho : IsOpen B)
    (h : ∀ X Y B₁ : Set ℂ, IsOpen X → IsOpen Y → IsOpen B₁ → B₁.Nonempty →
      closure X ⊆ Y → closure Y ⊆ E → closure Y ⊆ B₁ → closure B₁ ⊆ B →
      mutualInfo Ω (M X) (M A).commutant - mutualInfo Ω (M Y) (M B₁).commutant ≤ c) :
    chargeAt Ω (M B).commutant (M A).commutant (M E) ≤ ENNReal.ofReal c := by
  apply charge_of_interior v hm hc hfi he hb ha hne hi hj
  intro Y hy hy'
  have hb' := hb.subset (subset_closure.trans hy')
  have hf := hfi _ _ hy hb' ha hne (hy'.trans hi)
  have hd : Apart (M A).commutant (M Y) :=
    anti (hm.isotone (subset_closure.trans (hy'.trans hi)))
  apply remove_inner v hm hg hfi hy hb' ho (hne.mono hj) (hy'.trans (hi.trans hj))
  intro B₁ ho' hn h₁ h₂
  obtain ⟨p,hp⟩ := exists_probe_exhaustion hy
  have ht := hf.tendsto_inner_left v.unit hd.symm (hp.inner hm.isotone hc hy hb' Ω)
  exact le_of_tendsto' (ht.sub_const _) fun n => h _ Y B₁ (hp.open_set n) hy ho' hn
    (hp.inside n) hy' h₁ h₂

end UniqueCFT.Entropy.Isolated
end
