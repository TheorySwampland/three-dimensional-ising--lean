module

public import UniqueCFT.Entropy.Pulse.Reflection
public import UniqueCFT.Entropy.WordMotion

/-! Antiunitary transport of a spatial test, retaining both the
interior matrix sequence and the cyclic reserve for every index. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Conjugation

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} {Ω : H} (J : Conjugation H)

theorem image_commutant (A : VonNeumannAlgebra H) :
    J.image A.commutant = (J.image A).commutant := by
  apply VonNeumannAlgebra.ext
  intro x
  rw [mem_image, VonNeumannAlgebra.mem_commutant_iff, VonNeumannAlgebra.mem_commutant_iff]
  constructor
  · intro h y hy
    simpa only [push_twice] using J.push_commute (h _ (J.mem_image.mp hy))
  · intro h y hy
    simpa only [push_twice] using J.push_commute (h _ (J.push_mem_image hy))

theorem image_apart (h : Apart A B) : Apart (J.image A) (J.image B) := by
  rw [Apart, ← image_commutant]
  exact J.image_mono h

theorem image_cyclic (h : Cyclic A Ω) : Cyclic (J.image A) (J.act Ω) := by
  intro x
  have he := image_closure_subset_closure_image J.act.continuous
    (Set.mem_image_of_mem J.act (h (J.act x)))
  rw [J.twice] at he
  apply closure_mono _ he
  rintro _ ⟨_,⟨f,rfl⟩,rfl⟩
  refine ⟨⟨_,J.push_mem_image f.property⟩,?_⟩
  change J.push f.val (J.act Ω) = J.act (f.val Ω)
  rw [push_apply,twice]

theorem image_matrices {S : ℕ → VonNeumannAlgebra H} (h : Matrices atTop S A) :
    Matrices atTop (fun n => J.image (S n)) (J.image A) := by
  refine ⟨fun n => J.factor (h.factor n),fun n => J.image_mono (h.subset n),?_⟩
  intro x hx
  obtain ⟨y,K,hy,hk,hv⟩ := h.recover (J.push x) hx
  refine ⟨fun n => J.push (y n), K, fun n => J.push_mem_image (hy n),
    fun n => (J.push_norm_le _).trans (hk n), ?_⟩
  intro v
  obtain ⟨h₁,h₂⟩ := hv (J.act v)
  constructor
  · simpa only [Function.comp_def, push_apply, twice] using (J.act.continuous.tendsto _).comp h₁
  · simpa only [Function.comp_def, ← push_star, push_apply, twice] using
      (J.act.continuous.tendsto _).comp h₂

def image_interior (p : Interior Ω A) : Interior (J.act Ω) (J.image A) where
  seq n := J.image (p.seq n)
  matrix := J.image_matrices p.matrix
  exterior := by rw [← image_commutant]; exact J.image_cyclic p.exterior
  reserve n := by
    obtain ⟨T,ht,hs,hc⟩ := p.reserve n
    exact ⟨J.image T,J.image_mono ht,J.image_apart hs,J.image_cyclic hc⟩

theorem spatial_test_image (h : (spatialGain Ω).test A) :
    (spatialGain (J.act Ω)).test (J.image A) := by
  change Factor A ∨ Nonempty (Interior Ω A) at h
  exact h.imp (J.factor) (Nonempty.map (J.image_interior))

end UniqueCFT.Entropy.PulseWord.Algebra.Conjugation
end
