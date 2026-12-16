module

public import UniqueCFT.Entropy.WordCompression
public import UniqueCFT.Entropy.WordInner

/-! Restrict a representation to the image of a Hilbert space
isometry. Operators preserving that image in both directions form a
star algebra after restriction. Its bicommutant acts on the vacuum by
limits of these restrictions, including on adjoint vectors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.RecordCopy

open Filter Topology

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
    {J : H →ₗᵢ[ℂ] K} {x y : H →L[ℂ] H} {X Y : K →L[ℂ] K}

def Acts (J : H →ₗᵢ[ℂ] K) (x : H →L[ℂ] H) (X : K →L[ℂ] K) : Prop :=
  (∀ v, X (J v) = J (x v)) ∧ (∀ v, star X (J v) = J (star x v))

theorem Acts.add (hx : Acts J x X) (hy : Acts J y Y) : Acts J (x+y) (X+Y) := by
  constructor <;> intro v <;>
    simp only [star_add,add_apply,hx.1,hy.1,hx.2,hy.2,map_add]

theorem Acts.mul (hx : Acts J x X) (hy : Acts J y Y) : Acts J (x*y) (X*Y) := by
  constructor <;> intro v <;>
    simp only [star_mul,mul_apply_eq_comp,hx.1,hy.1,hx.2,hy.2]

theorem Acts.starred (hx : Acts J x X) : Acts J (star x) (star X) :=
  ⟨hx.2,by simpa only [star_star] using hx.1⟩

theorem Acts.smul (hx : Acts J x X) (c : ℂ) : Acts J (c • x) (c • X) := by
  constructor <;> intro v <;>
    simp only [star_smul,smul_apply,hx.1,hx.2,map_smul]

theorem acts_one (J : H →ₗᵢ[ℂ] K) : Acts J 1 1 :=
  ⟨fun _ => rfl,by simp only [star_one,one_apply_eq_self,implies_true]⟩

def model (J : H →ₗᵢ[ℂ] K) (D : VonNeumannAlgebra K) :
    StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {x | ∃ X ∈ D, Acts J x X}
  add_mem' := by
    rintro _ _ ⟨X,hX,hx⟩ ⟨Y,hY,hy⟩
    exact ⟨_,add_mem hX hY,hx.add hy⟩
  mul_mem' := by
    rintro _ _ ⟨X,hX,hx⟩ ⟨Y,hY,hy⟩
    exact ⟨_,mul_mem hX hY,hx.mul hy⟩
  star_mem' := by
    rintro _ ⟨X,hX,hx⟩
    exact ⟨_,star_mem hX,hx.starred⟩
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨_,D.toStarSubalgebra.smul_mem (one_mem _) c,(acts_one J).smul c⟩

variable {D : VonNeumannAlgebra K} {A B : VonNeumannAlgebra H}

theorem generated (ha : ∀ a ∈ A, a ∈ model J D) (hb : ∀ b ∈ B, b ∈ model J D)
    (hx : x ∈ join A B) :
    x ∈ (model J D : Set (H →L[ℂ] H)).centralizer.centralizer := by
  intro y hy
  have hc : y ∈ (join A B).commutant := by
    rw [commutant_join]
    exact ⟨VonNeumannAlgebra.mem_commutant_iff.mpr (fun z hz => hy z (ha z hz)),
      VonNeumannAlgebra.mem_commutant_iff.mpr (fun z hz => hy z (hb z hz))⟩
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hc _ hx).symm

theorem recover (Ω : H)
    (hx : x ∈ (model J D : Set (H →L[ℂ] H)).centralizer.centralizer) :
    ∃ X : ℕ → K →L[ℂ] K, (∀ n, X n ∈ D) ∧
      Tendsto (fun n => X n (J Ω)) atTop (𝓝 (J (x Ω))) ∧
      Tendsto (fun n => star (X n) (J Ω)) atTop (𝓝 (J (star x Ω))) := by
  have hu : Double.graph Ω x ∈ closure
      ((Double.graphs (model J D) Ω : Submodule ℝ (Double.Space H)) : Set (Double.Space H)) :=
    Double.graph_closed hx Ω
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp hu
  have hp (n : ℕ) : ∃ Y ∈ D, Y (J Ω) = J ((Double.proj true) (z n)) ∧
      star Y (J Ω) = J ((Double.proj false) (z n)) := by
    obtain ⟨a,⟨Y,hY,ha⟩,he⟩ := hz n
    rw [←he]
    exact ⟨Y,hY,ha.1 Ω,ha.2 Ω⟩
  choose X hX h₁ h₂ using hp
  refine ⟨X,hX,?_,?_⟩
  · simp_rw [h₁]
    exact (J.continuous.comp (Double.proj true).continuous).continuousAt.tendsto.comp ht
  simp_rw [h₂]
  exact (J.continuous.comp (Double.proj false).continuous).continuousAt.tendsto.comp ht

end UniqueCFT.Entropy.PulseWord.Algebra.RecordCopy
end
