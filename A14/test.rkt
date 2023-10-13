#lang racket

(require "../chez-init.rkt")
(require racket/trace)


(define-datatype environment environment?
  [mydata
   (vals (or (list-of? number?) number?))])