import ABG4.ExprAxisDerivative

open ABG4.ExprAxisDerivative ABG4.ModalPartialJet

#print axioms axisDerivative_guarded
#print axioms axisDerivative_hasDerivAt
#print axioms hessianExpr_guarded
#print axioms H_line_fourth
#print axioms H_line_fourth_box

#eval [(fourthExpr .u).inputs.card, (fourthExpr .v).inputs.card]
#eval [(fourthExpr .u).inputs.sup (fun a => a.u + a.v + a.z),
       (fourthExpr .v).inputs.sup (fun a => a.u + a.v + a.z)]
