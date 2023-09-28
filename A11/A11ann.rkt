#lang racket

(require "../chez-init.rkt")
(require racket/trace)
(provide bintree-to-list bintree-add leaf-node interior-node parse-exp unparse-exp)


(define-datatype bintree bintree?
  (leaf-node
   (datum number?))
  (interior-node
   (key symbol?)
   (left-tree bintree?)
   (right-tree bintree?)))

; I've provide this one as a sample to you.
; It's used by the testcases though  so don't mess with it.
(define bintree-to-list
  (lambda (bt)
    (cases bintree bt
      [interior-node (value left right)
                     (list value
                           (bintree-to-list left)
                           (bintree-to-list right))]
      [leaf-node (datum)
                 datum])))
                
; Here's the one you need to solve
(define bintree-add
  (lambda (bt num)
    (cases bintree bt
      [leaf-node (datum) (leaf-node (+ datum num))]
      [interior-node (key left right)
                     (interior-node key (bintree-add left num)(bintree-add right num))])))


; This is a parser for simple Scheme expressions, 
; such as those in EOPL, 3.1 thru 3.3.

; You will want to replace this with your parser that includes more expression types, more options for these types, and error-checking.
(define-datatype expression expression?
  [var-exp
   (id symbol?)]
  [bool-exp
   (data boolean?)]
  [string-exp
   (data string?)]
  ;fixed length seq of values (make vector len initialValEverythingIs)
  [vec-exp           
   (data vector?)]
  ;a literal expression can be a symb, numb, or a list
  ;why don't we have a seperate case for numb or list#?
  [lit-exp           
   (data (lambda (x) (or (symbol? x) (number? x) (list? x))))]


  ;why are there two of these???????????#?
  [lambda-exp        
   (args (list-of? symbol?))   ;list-of? check if proc is true in every item in args
   (body (list-of? expression?))]    ;expression can kinda be anything

  ;the inner parts of (lambda (args) (body))
  [var-args-lambda-exp
   (args (list-of? symbol?))
   (body (list-of? expression?))]


  
  ;application: a procedure acting on its args grouped together
  [app-exp
   (rator expression?)   ;operator
   (rand (list-of? expression?))]  ;operand

  ;id = the thing you're changing the value of
  ;var-exp = however you're producing thew neew value
  [set!-exp
   (id symbol?)
   (var-exp expression?)]
  
  [if-else-exp
   (condit expression?)
   (then expression?)
   (else expression?)]
  [if-exp
   (condit expression?)
   (then expression?)]

  ;syms = names of the vars
  ;values = actual values you set the vars
  ;body = the rest of the expression that comes after defining the vars
  [let-exp
   (syms (list-of? symbol?))
   (values (list-of? expression?))
   (body (list-of? expression?))]
  [let*-exp
   (syms (list-of? symbol?))
   (values (list-of? expression?))
   (body (list-of? expression?))]
  [letrec-exp
   (syms (list-of? symbol?))
   (values (list-of? expression?))
   (body (list-of? expression?))]
  ;name = the recursive procedure you call
  [named-let-exp
   (name symbol?)
   (syms (list-of? symbol?))
   (values (list-of? expression?))
   (body (list-of? expression?))])

;------------------------------------------------------
; Procedures to make the parser a little bit saner.
(define 1st car)
(define 2nd cadr)
(define 3rd caddr)
(define 4th cadddr)

(define parse-exp     
  (lambda (datum)
    (cond
      ;check if datum is one of the simple types
      [(null? datum) (error 'parse-exp "null exp: ~s" datum)]
      [(symbol? datum) (var-exp datum)]
      [(number? datum) (lit-exp datum)]
      [(boolean? datum) (bool-exp datum)]
      [(string? datum) (string-exp datum)]
      [(vector? datum) (vec-exp datum)]
      [(string? datum) (string-exp datum)]
      ;quote-statements (quote (a 9 c))
      [(equal? (car datum) 'quote) (cond
                                     ;(  quote (a b c)) -> turns into an unevaluated list
                                     [(list? (cadr datum)) (lit-exp (cadr datum))]
                                     ; ( quote a ) -> turns it into a symbol
                                     [(symbol? (cadr datum)) (lit-exp (cadr datum))]
                                     [else (parse-exp (cadr datum))])]
      ;set-statements
      [(equal? (car datum) 'set!)
       (cond
         [(not (equal? (length datum) 3))  (error 'parse-exp "parse-error" )]
         [else (set!-exp (cadr datum)
                         (parse-exp (caddr datum)))])]

      ;if-statements
      [(equal? (car datum) 'if)
       (make-if datum)]

      ;what does (pair) have to do with lambda, quote#?
      ;there are never any valid lambda/let pairs??#?
      [(pair? datum)
       (cond
         [(eqv? (car datum) 'lambda) ;some lambdas are pairs
          (make-lambda datum)]
         [(eqv? (car datum) 'quote) ;isn't this (quote (a b)) already captured above#?
          (lit-exp datum)]
         [(eqv? (car datum) 'let) ;some lets are pairs
          (make-let datum)]
         [(eqv? (car datum) 'let*)
          (make-let* datum)]
         [(eqv? (car datum) 'letrec)
          (make-letrec datum)]
         [else (cond
                 [(not (list? datum)) (error 'parse-exp "parse-error" )]
                 [else (app-exp (parse-exp (1st datum))
                                (map parse-exp (cdr datum)))])])]
      [else (error 'parse-exp "bad expression: ~s" datum)])))

(define make-lambda
  (lambda (datum)
    (cond
      [(< (length datum) 3)  (error 'parse-exp "parse-error" )]
      [(not (list? (2nd datum))) (var-args-lambda-exp (parse-exp (2nd datum))
                                                      (map parse-exp (cddr datum)))]
      ;andmap returns true if every single thing symbol? applies to is true
      ;checks to make sure each argument is a valid
      [(not (andmap symbol? (2nd datum))) (error 'parse-exp "parse-error" )]
      ;else: make it an expression
      [else (lambda-exp
             (2nd datum)
             (map parse-exp (cddr datum)))])))

(define make-if
  (lambda (datum)
    (cond
      [(or (< (length datum) 3) (> (length datum) 4)) (error 'parse-exp "parse-error" )]     
      [(null? (2nd datum)) (error 'parse-exp "parse-error" )]
      [else (if (equal? (length datum) 3)
                (if-exp (parse-exp (2nd datum)) (parse-exp(3rd datum)))
                (if-else-exp (parse-exp (2nd datum)) (parse-exp (3rd datum)) (parse-exp (4th datum))))]
      )))

;(let ((var val)) body)
(define make-let
  (lambda (datum)
    (cond
      [(not (list? (2nd datum))) (make-named-let datum)]
      [(not ;checks if each var assigned value in (let) is valid
        (andmap
         (lambda (x)
           (and (pair? x) (list? x) (= (length x) 2)))
         (2nd datum)))  (error 'parse-exp "parse-error" )]
      [(<= (length datum) 2) (error 'parse-exp "parse-error" )]
      [(not
        (andmap
         (lambda (x)
           (symbol? (car x)))
         (2nd datum)))(error 'parse-exp "parse-error" )]
      ;what is this checking in the body of the let#?
      [(ormap null? (cddr datum))  (error 'parse-exp "parse-error" )]
      [else (let-exp
             (map car (2nd datum))
             (map (lambda (x) (parse-exp (cadr x))) (2nd datum))
             (map parse-exp (cddr datum)))])))

(define make-let*
  (lambda (datum)
    (cond
      [(not (list? (2nd datum))) (error 'parse-exp "parse-error" )]
      [(not(andmap (lambda (x) (and (pair? x) (list? x) (= (length x) 2))) (2nd datum)))  (error 'parse-exp "parse-error" )]
      [(<= (length datum) 2) (error 'parse-exp "parse-error" )]
      [(not (andmap (lambda (x) (symbol? (car x))) (2nd datum))) (error 'parse-exp "parse-error" )]
      [(ormap null? (cddr datum))  (error 'parse-exp "parse-error" )]
      [else (let*-exp
             (map car (2nd datum))
             (map (lambda (x) (parse-exp (cadr x))) (2nd datum))
             (map parse-exp (cddr datum)))])))

(define make-letrec
  (lambda (datum)
    (cond
      [(not (list? (2nd datum))) (error 'parse-exp "parse-error" )]
      [(not(andmap (lambda (x) (and (pair? x) (list? x) (= (length x) 2))) (2nd datum)))  (error 'parse-exp "parse-error" )]
      [(<= (length datum) 2) (error 'parse-exp "parse-error" )]
      [(not (andmap (lambda (x) (symbol? (car x))) (2nd datum))) (error 'parse-exp "parse-error" )]
      [(ormap null? (cddr datum))  (error 'parse-exp "parse-error" )]
      [else (letrec-exp
             (map car (2nd datum))
             (map (lambda (x) (parse-exp (cadr x))) (2nd datum))
             (map parse-exp (cddr datum)))])))

(define make-named-let
  (lambda (datum)
    (cond
      [(not (list? (3rd datum))) (error 'parse-exp "parse-error" )]
      [(not(andmap (lambda (x) (and (pair? x) (list? x) (= (length x) 2))) (3rd datum)))  (error 'parse-exp "parse-error" )]
      [(<= (length datum) 3) (error 'parse-exp "parse-error" )]
      [(not (andmap (lambda (x) (symbol? (car x))) (3rd datum))) (error 'parse-exp "parse-error" )]
      [(ormap null? (cdddr datum))  (error 'parse-exp "parse-error" )]
      [else (named-let-exp
             (2nd datum)
             (map car (2nd datum))
             (map (lambda (x) (parse-exp (cadr x))) (2nd datum))
             (map parse-exp (cdddr datum)))])))


(define unparse-exp
  (lambda (exp)
    (cases expression exp
      [var-exp (id) id]
      [lit-exp (num) num]
      [bool-exp (datum) datum]
      [vec-exp (vec) vec]
      [string-exp (str) str]
      
      [lambda-exp (id body) (apply list 'lambda id (map unparse-exp body))]
      [var-args-lambda-exp (sym exp) (apply list 'lambda (unparse-exp sym) (map unparse-exp exp))];
      
      [set!-exp (id exp) (apply list 'set! id (unparse-exp exp))]
      
      [if-exp (cond then) (list 'if (unparse-exp cond) (unparse-exp then))]
      [if-else-exp (cond then else) (list 'if (unparse-exp cond) (unparse-exp then) (unparse-exp else))]
      
      [let-exp (varvalues body) (apply list 'let (list (map unparse-exp varvalues)) (map unparse-exp body))]
      [let*-exp (varvalues body) (apply list 'let* (map unparse-exp varvalues) (map unparse-exp body))]
      [letrec-exp (varvalues body) (apply list 'letrec (map unparse-exp varvalues) (map unparse-exp body))]
      [named-let-exp (name sym value exp) (display "named-let-exp")];
      
      [app-exp (rator rand) (cons (unparse-exp rator) (map unparse-exp rand))])))

; An auxiliary procedure that could be helpful.
(define var-exp?
  (lambda (x)
    (cases expression x
      [var-exp (id) #t]
      [else #f])))

(trace parce-exp)


;;--------  Used by the testing mechanism   ------------------

(define-syntax nyi
  (syntax-rules ()
    ([_]
     [error "nyi"])))
