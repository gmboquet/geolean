import GeoLean.Geometry.FacetConormal
namespace GeoLean.FacetConormalGuards
open GeoLean.Geometry.FacetConormal

theorem continuous_2d : dot (![0,1] : Vector 2) (![0,-1]) + dot (![0,1]) (![0,1]) = 0 := by
  norm_num [dot,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem discontinuous_2d : dot (![0,1] : Vector 2) (![0,-1]) + dot (![0,2]) (![0,1]) ≠ 0 := by
  norm_num [dot,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem continuous_3d : dot (![0,0,1] : Vector 3) (![0,0,-1]) + dot (![0,0,1]) (![0,0,1]) = 0 := by
  norm_num [dot,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem discontinuous_3d : dot (![0,0,1] : Vector 3) (![0,0,-1]) + dot (![0,0,2]) (![0,0,1]) ≠ 0 := by
  norm_num [dot,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem inverse_height_cancellation_2d : dot (![0,1] : Vector 2) (![0,-1]) + dot (![0,2]) (![0,1/2]) = 0 := by
  norm_num [dot,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem inverse_height_cancellation_3d : dot (![0,0,1] : Vector 3) (![0,0,-1]) + dot (![0,0,2]) (![0,0,1/2]) = 0 := by
  norm_num [dot,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem same_tangential_jump_2d : dot (![0,1] : Vector 2) (![0,-1]) + dot (![4,1]) (![0,1]) = 0 := by
  norm_num [dot,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem degenerate_face_is_not_outward : ¬ dot (conormal (![0,1] : Vector 2) (![0,0]) (![1,0])) (![1,0]) < 0 := by
  norm_num [conormal,orient,dot,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

#print axioms continuous_2d
#print axioms discontinuous_2d
#print axioms continuous_3d
#print axioms discontinuous_3d
#print axioms inverse_height_cancellation_2d
#print axioms inverse_height_cancellation_3d
#print axioms same_tangential_jump_2d
#print axioms degenerate_face_is_not_outward
end GeoLean.FacetConormalGuards
