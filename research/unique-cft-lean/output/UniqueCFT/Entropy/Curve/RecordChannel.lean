module

public import UniqueCFT.Entropy.Curve.CopyRead
public import UniqueCFT.Entropy.WordTransfer
public import UniqueCFT.Entropy.Pulse.Increment

/-! Copy a finite record using the internal unitaries of a moving
matrix approximation of its quantum window. The comparison is uniform
over the two nested commuting partners. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Amplification Geometry.Wedge Filter
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E B P Q : VonNeumannAlgebra H} {n : ℕ} [NeZero n] {Ω : H}
    {S : ℕ → VonNeumannAlgebra H}
    {U : Space (Fin n) H →L[ℂ] Space (Fin n) H}

theorem record_unitary_limit (hU : star U = U) (hU' : U * U = 1)
    (hu : U ∈ ampli (Fin n) E) (hi : E ≤ B) (hs : Matrices atTop S B) :
    ∃ u : ℕ → unitary (Space (Fin n) H →L[ℂ] Space (Fin n) H),
      (∀ m, (u m).val ∈ ampli (Fin n) (S m)) ∧
      ∀ v, Tendsto (fun m => (u m).val v) atTop (𝓝 (U v)) := by
  choose y K hy _ hv using fun i j => hs.recover _ (hi (entry_mem hu i j))
  refine Double.unitary_approx (b := fun m => blocks (fun i j => y i j m))
    hU hU' (fun m => blocks_mem fun i j => hy i j m) ?_ ?_
  · intro v
    simpa only [blocks_entry] using blocks_limit (T := entry U)
      (Y := fun m i j => y i j m) (fun i j x => (hv i j x).1) v
  intro v
  simp only [blocks_star]
  have he : star U = blocks (fun i j => star (entry U j i)) :=
    (congrArg star (blocks_entry U)).symm.trans (blocks_star _)
  rw [he]
  exact blocks_limit (Y := fun m i j => star (y j i m)) (fun i j x => (hv j i x).2) v

theorem RecordChart.read_limit (e : RecordChart E n) (hΩ : ‖Ω‖ = 1) (hp : Apart P E)
    {u : ℕ → unitary (Space (Fin n) H →L[ℂ] Space (Fin n) H)}
    (hv : Tendsto (fun m => (u m).val (put (0 : Fin n) Ω)) atTop (𝓝 (e.embed Ω))) :
    Tendsto (fun m => mutualInfo (motion (u m) (put (0 : Fin n) Ω))
      (ancilla (Fin n) H) (lift (Fin n) P)) atTop (𝓝 (mutualInfo Ω E P)) := by
  have hn : ‖e.embed Ω‖ = 1 := by rw [e.embed.norm_map,hΩ]
  rw [mutual_swap hΩ hp.symm,e.mutual_record hΩ hp,mutual_swap hn (apart_ancilla _ _)]
  exact (ancilla_factor n hΩ).mutual_tendsto hn (apart_ancilla _ _).symm hv
    (fun m => by change ‖motion (u m) (put (0 : Fin n) Ω)‖ = 1
                 rw [LinearIsometryEquiv.norm_map,put_norm,hΩ])

theorem RecordChart.gain_le_of_copy (e : RecordChart E n) (hΩ : ‖Ω‖ = 1)
    (hf : FiniteChain (put (0 : Fin n) Ω)) (hi : E ≤ B) (hb : Approximable B)
    (hpq : P ≤ Q) (hq : Apart Q B)
    (hU : star U = U) (hU' : U * U = 1) (hu : U ∈ ampli (Fin n) E)
    (he : U (put (0 : Fin n) Ω) = e.embed Ω) :
    ENNReal.ofReal (mutualInfo Ω E Q - mutualInfo Ω E P) ≤ chargeAt Ω P Q B := by
  obtain ⟨S,hs⟩ := hb
  obtain ⟨u,hm,ht⟩ := record_unitary_limit hU hU' hu hi hs
  have hv := ht (put (0 : Fin n) Ω)
  rw [he] at hv
  have hq' := e.read_limit hΩ (hq.mono le_rfl hi) hv
  have hp' := e.read_limit hΩ (hq.mono hpq hi) hv
  apply le_of_tendsto' (ENNReal.tendsto_ofReal (hq'.sub hp'))
  intro m
  exact (ENNReal.ofReal_le_ofReal (channel_gain_le 0 hΩ hf (hs.factor m) hpq
    (hq.mono le_rfl (hs.subset m)) (hm m))).trans
    (change_le (hs.factor m) (hs.subset m) _ _ _)

end UniqueCFT.Entropy.PulseWord.Algebra
end
