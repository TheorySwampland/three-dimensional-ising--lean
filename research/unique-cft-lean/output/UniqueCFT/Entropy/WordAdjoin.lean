module

public import UniqueCFT.Entropy.WordApproximation
import Mathlib.Tactic.Linarith

/-!
# Recovery after adjoining a fixed algebra

Each varying pair of algebras admits simultaneous vacuum approximation on
their join as soon as the generators admit bounded strong-star recovery.
The approximating vectors are chosen within a vanishing tolerance of the
distance to the graph, so all indices are retained.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S T : ℕ → VonNeumannAlgebra H} {P X : VonNeumannAlgebra H}
    {z : H →L[ℂ] H}

theorem graph_recovery (Ω : H)
    (hz : z ∈ ((limits S) : Set (H →L[ℂ] H)).centralizer.centralizer) :
    ∃ f : ℕ → H →L[ℂ] H, (∀ n, f n ∈ S n) ∧
      Tendsto (fun n => Double.graph Ω (f n)) atTop (𝓝 (Double.graph Ω z)) := by
  let d (n : ℕ) (a : S n) := dist (Double.graph Ω z) (Double.graph Ω a.val)
  have hn (n : ℕ) : Nonempty (S n) := ⟨⟨0, zero_mem _⟩⟩
  obtain ⟨u, _, hu, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hex (n : ℕ) : ∃ a : S n, d n a < (⨅ b, d n b) + u n :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (hu n))
  choose a ha using hex
  refine ⟨fun n => (a n).val, fun n => (a n).property, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have h₃ : 0 < ε / 3 := by linarith
  obtain ⟨b, hb, he⟩ := Double.exists_graph hz Ω h₃
  obtain ⟨f, hf, hv⟩ := Approx.graph_tendsto hb Ω
  filter_upwards [ht.eventually_lt_const h₃, Metric.tendsto_nhds.mp hv _ h₃] with n hn' hn''
  have hm : BddBelow (Set.range (d n)) := ⟨0, by rintro _ ⟨x, rfl⟩; exact dist_nonneg⟩
  have h₁ := ciInf_le hm (⟨f n, hf n⟩ : S n)
  have h₂ : d n ⟨f n, hf n⟩ < ε/3 + ε/3 :=
    (dist_triangle _ (Double.graph Ω b) _).trans_lt (add_lt_add he ((dist_comm _ _).trans_lt hn''))
  rw [dist_comm]
  change d n (a n) < ε
  linarith only [ha n, h₁, h₂, hn']

theorem inner_of_generators (Ω : H) (hs : ∀ n, S n ≤ join P X)
    (hp : ∀ a ∈ P, Approx S a) (hx : ∀ a ∈ X, Approx S a) : Inner Ω S (join P X) := by
  refine ⟨hs, ?_⟩
  intro z hz
  have he : z ∈ ((limits S) : Set (H →L[ℂ] H)).centralizer.centralizer := by
    intro a ha
    have hc : a ∈ (join P X).commutant := by
      rw [commutant_join]
      exact ⟨VonNeumannAlgebra.mem_commutant_iff.mpr (fun x h => ha x (hp x h)),
        VonNeumannAlgebra.mem_commutant_iff.mpr (fun x h => ha x (hx x h))⟩
    exact (VonNeumannAlgebra.mem_commutant_iff.mp hc z hz).symm
  obtain ⟨f, hf, hv⟩ := graph_recovery Ω he
  exact ⟨f, hf, ((Double.proj true).continuous.tendsto _).comp hv,
    ((Double.proj false).continuous.tendsto _).comp hv⟩

theorem Approx.mono (h : Approx S z) (hle : ∀ n, S n ≤ T n) : Approx T z := by
  obtain ⟨f, K, hf, hk, hv⟩ := h
  exact ⟨f, K, fun n => hle n (hf n), hk, hv⟩

theorem Matrices.join_inner (hs : Matrices atTop S P) (ht : Matrices atTop T X) (Ω : H) :
    Inner Ω (fun n => join (S n) (T n)) (join P X) :=
  inner_of_generators Ω (fun n => join_mono (hs.subset n) (ht.subset n))
    (fun a ha => Approx.mono (hs.recover a ha) (fun _ => le_join_left _ _))
    (fun a ha => Approx.mono (ht.recover a ha) (fun _ => le_join_right _ _))

theorem Matrices.adjoin (hs : Matrices atTop S X) (P : VonNeumannAlgebra H) (Ω : H) :
    Inner Ω (fun n => join P (S n)) (join P X) :=
  inner_of_generators Ω (fun n => join_mono le_rfl (hs.subset n))
    (fun _ ha => Approx.constant (fun _ => le_join_left _ _ ha))
    (fun a ha => Approx.mono (hs.recover a ha) (fun _ => le_join_right _ _))

/-- The adjoining property used by the two chain rules follows from the
concrete double-commutant definition, even without commutativity. -/
theorem adjoins (Ω : H) : Adjoins Ω := fun {_ _ P} hs _ => hs.adjoin P Ω

end UniqueCFT.Entropy.PulseWord.Algebra
end
