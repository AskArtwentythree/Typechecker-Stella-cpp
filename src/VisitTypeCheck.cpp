#include "VisitTypeCheck.h"
#include <bits/stdc++.h>
#include <set>

namespace Stella
{
  void VisitTypeCheck::visitProgram(Program *t) {}                   // abstract class
  void VisitTypeCheck::visitLanguageDecl(LanguageDecl *t) {}         // abstract class
  void VisitTypeCheck::visitExtension(Extension *t) {}               // abstract class
  void VisitTypeCheck::visitDecl(Decl *t) {}                         // abstract class
  void VisitTypeCheck::visitLocalDecl(LocalDecl *t) {}               // abstract class
  void VisitTypeCheck::visitAnnotation(Annotation *t) {}             // abstract class
  void VisitTypeCheck::visitParamDecl(ParamDecl *t) {}               // abstract class
  void VisitTypeCheck::visitReturnType(ReturnType *t) {}             // abstract class
  void VisitTypeCheck::visitThrowType(ThrowType *t) {}               // abstract class
  void VisitTypeCheck::visitType(Type *t) {}                         // abstract class
  void VisitTypeCheck::visitMatchCase(MatchCase *t) {}               // abstract class
  void VisitTypeCheck::visitOptionalTyping(OptionalTyping *t) {}     // abstract class
  void VisitTypeCheck::visitPatternData(PatternData *t) {}           // abstract class
  void VisitTypeCheck::visitExprData(ExprData *t) {}                 // abstract class
  void VisitTypeCheck::visitPattern(Pattern *t) {}                   // abstract class
  void VisitTypeCheck::visitLabelledPattern(LabelledPattern *t) {}   // abstract class
  void VisitTypeCheck::visitBinding(Binding *t) {}                   // abstract class
  void VisitTypeCheck::visitExpr(Expr *t) {}                         // abstract class
  void VisitTypeCheck::visitPatternBinding(PatternBinding *t) {}     // abstract class
  void VisitTypeCheck::visitVariantFieldType(VariantFieldType *t) {} // abstract class
  void VisitTypeCheck::visitRecordFieldType(RecordFieldType *t) {}   // abstract class
  void VisitTypeCheck::visitTyping(Typing *t) {}                     // abstract class
  void VisitTypeCheck::visitPatternCastAs(PatternCastAs *t) {}       // abstract class
  void VisitTypeCheck::visitTryCastAs(TryCastAs *t) {}               // abstract class
  void VisitTypeCheck::visitPatternAsc(PatternAsc *t) {}             // abstract class

  Substitution VisitTypeCheck::globalSubst = {};

  bool unifyErrorPrinted = false;

  Type *normalizeTypeVariables(Type *type)
  {
    std::map<std::string, std::string> renaming;
    int counter = 0;

    std::function<Type *(Type *)> recurse = [&](Type *t) -> Type *
    {
      if (auto var = dynamic_cast<TypeVar *>(t))
      {
        std::string name = var->stellaident_;
        if (renaming.find(name) == renaming.end())
        {
          renaming[name] = "X" + std::to_string(counter++);
        }
        return new TypeVar(renaming[name]);
      }
      else if (auto fun = dynamic_cast<TypeFun *>(t))
      {
        ListType *newParams = new ListType();
        for (auto param : *(fun->listtype_))
        {
          newParams->push_back(recurse(param));
        }
        Type *newReturn = recurse(fun->type_);
        return new TypeFun(newParams, newReturn);
      }
      else if (auto forall = dynamic_cast<TypeForAll *>(t))
      {
        ListStellaIdent *newParams = new ListStellaIdent();
        for (const auto &param : *(forall->liststellaident_))
        {
          renaming[param] = "X" + std::to_string(counter++);
          newParams->push_back(renaming[param]);
        }
        Type *newBody = recurse(forall->type_);
        return new TypeForAll(newParams, newBody);
      }
      return t;
    };

    return recurse(type);
  }

  bool containsTypeVar(Type *type, const std::string &varName)
  {
    if (!type)
      return false;

    if (auto var = dynamic_cast<TypeVar *>(type))
    {
      return var->stellaident_ == varName;
    }

    if (auto fun = dynamic_cast<TypeFun *>(type))
    {
      for (auto param : *(fun->listtype_))
      {
        if (containsTypeVar(param, varName))
          return true;
      }
      return containsTypeVar(fun->type_, varName);
    }

    if (auto forall = dynamic_cast<TypeForAll *>(type))
    {
      for (const auto &param : *(forall->liststellaident_))
      {
        if (param == varName)
          return false;
      }
      return containsTypeVar(forall->type_, varName);
    }

    if (auto tuple = dynamic_cast<TypeTuple *>(type))
    {
      for (auto elem : *(tuple->listtype_))
      {
        if (containsTypeVar(elem, varName))
          return true;
      }
    }

    if (auto list = dynamic_cast<TypeList *>(type))
    {
      return containsTypeVar(list->type_, varName);
    }

    if (auto ref = dynamic_cast<TypeRef *>(type))
    {
      return containsTypeVar(ref->type_, varName);
    }

    return false;
  }

  // заменяет type variables на соот тип в словаре
  Type *applySubstitution(Type *orig, Substitution &subst)
  {
    if (!orig)
      return nullptr;

    if (auto tv = dynamic_cast<TypeVar *>(orig))
    {
      auto it = subst.find(tv->stellaident_);
      if (it != subst.end())
      {
        return applySubstitution(it->second, subst);
      }
      return tv;
    }

    if (auto univ = dynamic_cast<TypeForAll *>(orig))
    {
      Type *newBody = applySubstitution(univ->type_, subst);
      return new TypeForAll(univ->liststellaident_, newBody);
    }

    if (auto tf = dynamic_cast<TypeFun *>(orig))
    {
      ListType *params = new ListType();
      for (auto &param : *(tf->listtype_))
      {
        params->push_back(applySubstitution(param, subst));
      }
      Type *newRet = applySubstitution(tf->type_, subst);
      return new TypeFun(params, newRet);
    }

    if (auto tuple = dynamic_cast<TypeTuple *>(orig))
    {
      ListType *newTypes = new ListType();
      for (auto &elem : *(tuple->listtype_))
      {
        newTypes->push_back(applySubstitution(elem, subst));
      }
      return new TypeTuple(newTypes);
    }

    if (auto list = dynamic_cast<TypeList *>(orig))
    {
      return new TypeList(applySubstitution(list->type_, subst));
    }

    if (auto ref = dynamic_cast<TypeRef *>(orig))
    {
      return new TypeRef(applySubstitution(ref->type_, subst));
    }

    return orig;
  }

  TypeVar *VisitTypeCheck::freshTypeVar()
  {
    static int counter = 0;
    return new TypeVar("X" + std::to_string(counter++));
  }

  void VisitTypeCheck::visitTypeAuto(TypeAuto *type_auto)
  {
    // std::cout << "visitTypeAuto" << std::endl;
    this->setReturnType(new TypeAuto());
  }

  void VisitTypeCheck::visitAProgram(AProgram *a_program)
  {
    /* Code For AProgram Goes Here */

    if (a_program->languagedecl_)             // a_program - это указатель на объект класса AProgram
      a_program->languagedecl_->accept(this); // у указателя a_program берётся поле lanuagedecl_(который тоже указатель)
    if (a_program->listextension_)            // берётся метод accept от this
      a_program->listextension_->accept(this);
    if (a_program->listdecl_)
      a_program->listdecl_->accept(this);

    if (!this->variables.count("main"))
    {
      std::cout << "ERROR_MISSING_MAIN" << std::endl;
      exit(1);
    }
  }

  void VisitTypeCheck::visitLanguageCore(LanguageCore *language_core)
  {
    /* Code For LanguageCore Goes Here */
  }

  void VisitTypeCheck::visitAnExtension(AnExtension *an_extension)
  {
    /* Code For AnExtension Goes Here */

    if (an_extension->listextensionname_)
      an_extension->listextensionname_->accept(this);
  }

  bool typesCmp(Type *subType, Type *superType);

  bool typeFunCmp(Type *subType, Type *superType)
  {
    auto showObj = new ShowAbsyn();
    std::string subTypeStr = showObj->show(subType);
    std::string superTypeStr = showObj->show(superType);
    if (subTypeStr.substr(0, 8) == "(TypeFun" &&
        superTypeStr.substr(0, 8) == "(TypeFun")
    {
      TypeFun *subTypeFun = (TypeFun *)subType;
      TypeFun *superTypeFun = (TypeFun *)superType;

      ListType::iterator it1 = superTypeFun->listtype_->begin();
      ListType::iterator it2 = subTypeFun->listtype_->begin();
      for (; it1 != superTypeFun->listtype_->end() && it2 < subTypeFun->listtype_->end(); ++it1, ++it2)
      {
        if (!typesCmp((*it1), (*it2)))
        {
          return false;
        }
      }

      return typesCmp(subTypeFun->type_, superTypeFun->type_);
    }

    return false;
  };

  bool baseCmp(Type *type1, Type *type2)
  {
    auto showObj = new ShowAbsyn();
    std::string type1Str = showObj->show(type1);
    std::string type2Str = showObj->show(type2);

    return type1Str == type2Str;
  }

  bool typeSumCmp(Type *type1, Type *type2)
  {
    auto showObj = new ShowAbsyn();
    std::string type1Str = showObj->show(type1);
    if (type1Str.substr(0, 8) == "(TypeSum")
    {
      TypeSum *type2Sum = (TypeSum *)type2;
      TypeSum *type1Sum = (TypeSum *)type1;

      if (!baseCmp(type2Sum->type_2, new TypeBottom()) && !baseCmp(type2Sum->type_1, new TypeBottom()))
        return (typeSumCmp(type1Sum->type_1, type2Sum->type_1) &&
                typeSumCmp(type1Sum->type_2, type2Sum->type_2));

      if (!baseCmp(type2Sum->type_1, new TypeBottom()))
        return typeSumCmp(type1Sum->type_1, type2Sum->type_1);

      if (!baseCmp(type2Sum->type_2, new TypeBottom()))
        return typeSumCmp(type1Sum->type_2, type2Sum->type_2);

      if (baseCmp(type2Sum->type_2, new TypeBottom()) && baseCmp(type2Sum->type_1, new TypeBottom()))
        return false;

      return false;
    }
    else
    {
      return baseCmp(type1, type2);
    }
  };

  bool typeRecordCmp(Type *subType, Type *superType)
  {
    auto showObj = new ShowAbsyn();
    std::string subTypeStr = showObj->show(subType);
    std::string superTypeStr = showObj->show(superType);
    if (subTypeStr.substr(0, 11) == "(TypeRecord" &&
        superTypeStr.substr(0, 11) == "(TypeRecord")
    {
      TypeRecord *subTypeRecord = (TypeRecord *)subType;
      TypeRecord *superTypeRecord = (TypeRecord *)superType;

      std::unordered_set<std::string> subFieldNames;
      for (ListRecordFieldType::iterator j = subTypeRecord->listrecordfieldtype_->begin();
           j != subTypeRecord->listrecordfieldtype_->end(); ++j)
      {
        ARecordFieldType *AFTj = (ARecordFieldType *)(*j);
        if (subFieldNames.find(AFTj->stellaident_) != subFieldNames.end())
        {
          // std::cout << "typeRecordCmp1" << std::endl;
          std::cout << "ERROR_UNEXPECTED_RECORD_FIELDS" << std::endl;
          exit(1);
        }
        subFieldNames.insert(AFTj->stellaident_);
      }

      for (ListRecordFieldType::iterator it = superTypeRecord->listrecordfieldtype_->begin();
           it != superTypeRecord->listrecordfieldtype_->end(); ++it)
      {
        ARecordFieldType *AFTi = (ARecordFieldType *)(*it);
        if (subFieldNames.find(AFTi->stellaident_) == subFieldNames.end())
        {
          std::cout << "ERROR_MISSING_RECORD_FIELDS" << std::endl;
          exit(1);
        }
      }

      bool ifSubType = true;
      for (ListRecordFieldType::iterator i = superTypeRecord->listrecordfieldtype_->begin();
           i != superTypeRecord->listrecordfieldtype_->end(); ++i)
      {
        ARecordFieldType *AFTi = (ARecordFieldType *)(*i);
        bool found = false;
        for (ListRecordFieldType::iterator j = subTypeRecord->listrecordfieldtype_->begin();
             j != subTypeRecord->listrecordfieldtype_->end(); ++j)
        {
          ARecordFieldType *AFTj = (ARecordFieldType *)(*j);
          if (AFTj->stellaident_ == AFTi->stellaident_)
          {
            if (typesCmp(AFTj->type_, AFTi->type_))
              found = true;
            else
            {
              // std::cout << "typeRecordCmp2" << std::endl;
              std::cout << "ERROR_UNEXPECTED_SUBTYPE" << std::endl; // проверка на дубликат
              exit(1);
            }
          }
        }
        if (!found)
          ifSubType = false;
      }
      return ifSubType;
    }
    else
    {
      // std::cout << "typeRecordCmp3" << std::endl;
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }
  }

  // a variant is a subtype of another variant if it has less variants
  bool typeVariantCmp(Type *sub, Type *sup)
  {
    TypeVariant *subVar = dynamic_cast<TypeVariant *>(sub);
    TypeVariant *supVar = dynamic_cast<TypeVariant *>(sup);
    if (!subVar || !supVar)
    {
      std::cout << "ERROR_UNEXPECTED_SUBTYPE" << std::endl;
      exit(1);
    }

    if (subVar->listvariantfieldtype_ == nullptr || subVar->listvariantfieldtype_->empty())
      return true;

    std::map<std::string, Type *> supFields;
    for (auto field : *(supVar->listvariantfieldtype_))
    {
      AVariantFieldType *AFT = (AVariantFieldType *)field;
      Type *fieldType = new TypeUnit();
      if (auto someTy = dynamic_cast<SomeTyping *>(AFT->optionaltyping_))
        fieldType = someTy->type_;
      supFields[AFT->stellaident_] = fieldType;
    }

    std::map<std::string, Type *> subFields;
    if (subVar->listvariantfieldtype_ != nullptr)
    {
      for (auto field : *(subVar->listvariantfieldtype_))
      {
        AVariantFieldType *AFT = (AVariantFieldType *)field;
        if (supFields.find(AFT->stellaident_) == supFields.end())
        {
          std::cout << "ERROR_UNEXPECTED_VARIANT_LABEL" << std::endl;
          exit(1);
        }

        Type *fieldType = new TypeUnit();
        if (auto someTy = dynamic_cast<SomeTyping *>(AFT->optionaltyping_))
          fieldType = someTy->type_;
        subFields[AFT->stellaident_] = fieldType;
      }
    }

    for (auto &kv : supFields)
    {
      const std::string &label = kv.first;
      Type *expectedFieldType = kv.second;
      Type *actualFieldType = nullptr;
      if (subFields.find(label) == subFields.end())
        actualFieldType = new TypeBottom();
      else
        actualFieldType = subFields[label];

      if (!typesCmp(actualFieldType, expectedFieldType))
        return false;
    }

    return true;
  }

  bool typesCmp(Type *subType, Type *superType)
  {
    auto showObj = new ShowAbsyn();
    std::string subTypeStr = showObj->show(subType);
    std::string superTypeStr = showObj->show(superType);

    if (dynamic_cast<TypeBottom *>(subType) != nullptr)
    {
      return true;
    }

    if (dynamic_cast<TypeTop *>(superType) != nullptr)
    {
      return true;
    }

    if (dynamic_cast<TypeTop *>(subType) != nullptr)
    {
      return dynamic_cast<TypeTop *>(superType) != nullptr;
    }

    if (dynamic_cast<TypeBottom *>(superType) != nullptr)
    {
      return dynamic_cast<TypeBottom *>(subType) != nullptr;
    }

    if (subTypeStr.substr(0, 8) == "(TypeFun" &&
        superTypeStr.substr(0, 8) == "(TypeFun")
    {
      TypeFun *subTypeFun = (TypeFun *)subType;
      TypeFun *superTypeFun = (TypeFun *)superType;

      ListType::iterator it1 = subTypeFun->listtype_->begin();
      ListType::iterator it2 = superTypeFun->listtype_->begin();
      for (; it1 != subTypeFun->listtype_->end() && it2 != superTypeFun->listtype_->end(); ++it1, ++it2)
      {
        if (!typesCmp(*it2, *it1))
        {
          return false;
        }
      }

      return typesCmp(subTypeFun->type_, superTypeFun->type_);
    }

    if (dynamic_cast<TypeSum *>(subType) != nullptr &&
        dynamic_cast<TypeSum *>(superType) != nullptr)
    {
      TypeSum *subSum = (TypeSum *)subType;
      TypeSum *superSum = (TypeSum *)superType;
      return typesCmp(subSum->type_1, superSum->type_1) &&
             typesCmp(subSum->type_2, superSum->type_2);
    }

    if (dynamic_cast<TypeRecord *>(subType) != nullptr &&
        dynamic_cast<TypeRecord *>(superType) != nullptr)
    {
      return typeRecordCmp(subType, superType);
    }

    if (dynamic_cast<TypeVariant *>(subType) != nullptr &&
        dynamic_cast<TypeVariant *>(superType) != nullptr)
    {
      return typeVariantCmp(subType, superType);
    }

    if (dynamic_cast<TypeList *>(subType) != nullptr &&
        dynamic_cast<TypeList *>(superType) != nullptr)
    {
      TypeList *subList = (TypeList *)subType;
      TypeList *superList = (TypeList *)superType;
      return typesCmp(subList->type_, superList->type_);
    }

    if (dynamic_cast<TypeRef *>(subType) != nullptr &&
        dynamic_cast<TypeRef *>(superType) != nullptr)
    {
      TypeRef *subRef = (TypeRef *)subType;
      TypeRef *superRef = (TypeRef *)superType;
      return typesCmp(subRef->type_, superRef->type_) &&
             typesCmp(superRef->type_, subRef->type_);
    }

    return baseCmp(subType, superType);
  }

  void nullptrCheck(Type *someType, int line_number, int char_number)
  {
    if (someType == nullptr)
    {
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1); // стоп
    }
  }

  TypeFun *groupFun(std::vector<Type *> Parameters, Type *ReturnType)
  {
    ListType *ListOfTypes = new ListType();
    for (int i = Parameters.size() - 1; i >= 0; --i)
      ListOfTypes = consListType(Parameters[i], ListOfTypes);

    TypeFun *Result = new TypeFun(ListOfTypes, ReturnType);

    return Result;
  }

  bool extraVariantLabels(Type *actual, Type *expected)
  {
    TypeVariant *actVar = dynamic_cast<TypeVariant *>(actual);
    TypeVariant *expVar = dynamic_cast<TypeVariant *>(expected);
    if (!actVar || !expVar)
      return false;

    std::map<std::string, Type *> actFields;
    for (auto field : *(actVar->listvariantfieldtype_))
    {
      AVariantFieldType *AFT = (AVariantFieldType *)field;
      Type *t = nullptr;
      if (auto someTy = dynamic_cast<SomeTyping *>(AFT->optionaltyping_))
        t = someTy->type_;
      else
        t = new TypeUnit();
      actFields[AFT->stellaident_] = t;
    }
    std::map<std::string, Type *> expFields;
    for (auto field : *(expVar->listvariantfieldtype_))
    {
      AVariantFieldType *AFT = (AVariantFieldType *)field;
      Type *t = nullptr;
      if (auto someTy = dynamic_cast<SomeTyping *>(AFT->optionaltyping_))
        t = someTy->type_;
      else
        t = new TypeUnit();
      expFields[AFT->stellaident_] = t;
    }
    for (auto &kv : actFields)
    {
      if (expFields.find(kv.first) == expFields.end())
        return true;
    }
    return false;
  }

  std::vector<std::pair<std::string, Type *>> extractFields(TypeRecord *record)
  {
    std::vector<std::pair<std::string, Type *>> fields;
    if (record->listrecordfieldtype_)
    {
      for (RecordFieldType *field : *(record->listrecordfieldtype_))
      {
        ARecordFieldType *aField = dynamic_cast<ARecordFieldType *>(field);
        if (aField)
        {
          fields.emplace_back(aField->stellaident_, aField->type_);
        }
      }
    }
    return fields;
  }

  bool isRecordSubtype(Type *sub, Type *sup)
  {
    TypeRecord *subRecord = dynamic_cast<TypeRecord *>(sub);
    TypeRecord *superRecord = dynamic_cast<TypeRecord *>(sup);
    if (!subRecord || !superRecord)
      return false;

    auto subFields = extractFields(subRecord);
    auto superFields = extractFields(superRecord);

    for (const auto &p : superFields)
    {
      bool found = false;
      for (const auto &q : subFields)
      {
        if (p.first == q.first && typesCmp(q.second, p.second))
        {
          found = true;
          break;
        }
      }
      if (!found)
        return false;
    }
    return true;
  }

  bool occursIn(TypeVar *tv, Type *t);

  bool occursIn(TypeVar *tv, Type *t)
  {
    if (TypeVar *tv2 = dynamic_cast<TypeVar *>(t))
    {
      return (tv->stellaident_ == tv2->stellaident_);
    }

    if (TypeFun *tf = dynamic_cast<TypeFun *>(t))
    {
      for (Type *paramType : *(tf->listtype_))
      {
        if (occursIn(tv, paramType))
          return true;
      }
      return occursIn(tv, tf->type_);
    }

    if (TypeSum *sum = dynamic_cast<TypeSum *>(t))
    {
      return occursIn(tv, sum->type_1) || occursIn(tv, sum->type_2);
    }

    if (TypeTuple *tuple = dynamic_cast<TypeTuple *>(t))
    {
      for (Type *elem : *(tuple->listtype_))
      {
        if (occursIn(tv, elem))
          return true;
      }
      return false;
    }

    if (TypeRecord *rec = dynamic_cast<TypeRecord *>(t))
    {
      for (RecordFieldType *field : *(rec->listrecordfieldtype_))
      {
        if (ARecordFieldType *aField = dynamic_cast<ARecordFieldType *>(field))
        {
          if (occursIn(tv, aField->type_))
            return true;
        }
      }
      return false;
    }

    if (TypeVariant *variant = dynamic_cast<TypeVariant *>(t))
    {
      for (VariantFieldType *vft : *(variant->listvariantfieldtype_))
      {
        if (AVariantFieldType *aVar = dynamic_cast<AVariantFieldType *>(vft))
        {
          if (SomeTyping *someTy = dynamic_cast<SomeTyping *>(aVar->optionaltyping_))
          {
            if (occursIn(tv, someTy->type_))
              return true;
          }
        }
      }
      return false;
    }

    if (TypeList *listTy = dynamic_cast<TypeList *>(t))
    {
      return occursIn(tv, listTy->type_);
    }

    if (TypeRef *refTy = dynamic_cast<TypeRef *>(t))
    {
      return occursIn(tv, refTy->type_);
    }

    return false;
  }

  bool isInvalidSubtype(Type *from, Type *to)
  {

    if (from == to)
      return false;

    if (dynamic_cast<TypeTop *>(to))
      return false;

    if (dynamic_cast<TypeBottom *>(from))
      return false;

    if ((dynamic_cast<TypeNat *>(from) || dynamic_cast<TypeBool *>(from) || dynamic_cast<TypeUnit *>(from)) &&
        (dynamic_cast<TypeNat *>(to) || dynamic_cast<TypeBool *>(to) || dynamic_cast<TypeUnit *>(to)))
    {
      return (!baseCmp(from, to));
    }

    if (auto fromRef = dynamic_cast<TypeRef *>(from))
    {
      if (auto toRef = dynamic_cast<TypeRef *>(to))
        return isInvalidSubtype(fromRef->type_, toRef->type_);
    }

    if (auto fromTuple = dynamic_cast<TypeTuple *>(from))
    {
      if (auto toTuple = dynamic_cast<TypeTuple *>(to))
      {
        if (fromTuple->listtype_->size() != toTuple->listtype_->size())
          return true;
        for (size_t i = 0; i < fromTuple->listtype_->size(); i++)
        {
          if (isInvalidSubtype((*fromTuple->listtype_)[i], (*toTuple->listtype_)[i]))
            return true;
        }
        return false;
      }
    }

    if (auto fromRec = dynamic_cast<TypeRecord *>(from))
    {
      if (auto toRec = dynamic_cast<TypeRecord *>(to))
      {
        return (!isRecordSubtype(from, to));
      }
    }

    return true;
  }

  bool missingFieldError(Type *sub, Type *sup)
  {
    TypeRecord *subRecord = dynamic_cast<TypeRecord *>(sub);
    TypeRecord *supRecord = dynamic_cast<TypeRecord *>(sup);
    if (!subRecord || !supRecord)
      return false;

    std::unordered_set<std::string> subNames;
    for (RecordFieldType *field : *(subRecord->listrecordfieldtype_))
    {
      ARecordFieldType *aField = dynamic_cast<ARecordFieldType *>(field);
      if (aField)
        subNames.insert(aField->stellaident_);
    }
    for (RecordFieldType *field : *(supRecord->listrecordfieldtype_))
    {
      ARecordFieldType *aField = dynamic_cast<ARecordFieldType *>(field);
      if (aField)
      {
        if (subNames.find(aField->stellaident_) == subNames.end())
          return true;
      }
    }
    return false;
  }

  bool unifyVar(TypeVar *tv, Type *t, Substitution &subst)
  {
    t = applySubstitution(t, subst);

    if (TypeVar *tv2 = dynamic_cast<TypeVar *>(t))
    {
      if (tv->stellaident_ == tv2->stellaident_)
      {
        return true;
      }
    }

    if (occursIn(tv, t))
    {
      std::cout << "ERROR_OCCURS_CHECK_INFINITE_TYPE" << std::endl;
      exit(1);
    }

    subst[tv->stellaident_] = t;
    return true;
  }

  bool unify(Type *&t1, Type *&t2, Substitution &subst)
  {
    t1 = normalizeTypeVariables(applySubstitution(t1, subst));
    t2 = normalizeTypeVariables(applySubstitution(t2, subst));

    if (typesCmp(t1, t2))
    {
      return true;
    }

    if (auto funType = dynamic_cast<TypeFun *>(t1))
    {
      if (!dynamic_cast<TypeForAll *>(funType->type_))
      {
        std::cout << "ERROR_NOT_A_GENERIC_FUNCTION" << std::endl;
        exit(1);
      }
    }

    if (TypeVar *tv1 = dynamic_cast<TypeVar *>(t1))
    {
      return unifyVar(tv1, t2, subst);
    }
    if (TypeVar *tv2 = dynamic_cast<TypeVar *>(t2))
    {
      return unifyVar(tv2, t1, subst);
    }

    if (TypeFun *fun1 = dynamic_cast<TypeFun *>(t1))
    {
      if (TypeFun *fun2 = dynamic_cast<TypeFun *>(t2))
      {
        if (fun1->listtype_->size() != fun2->listtype_->size())
        {
          return false;
        }

        for (size_t i = 0; i < fun1->listtype_->size(); i++)
        {
          if (!unify(fun1->listtype_->at(i), fun2->listtype_->at(i), subst))
          {
            return false;
          }
        }

        return unify(fun1->type_, fun2->type_, subst);
      }
    }

    if (TypeSum *sum1 = dynamic_cast<TypeSum *>(t1))
    {
      if (TypeSum *sum2 = dynamic_cast<TypeSum *>(t2))
      {
        return unify(sum1->type_1, sum2->type_2, subst);
      }
    }

    if (TypeTuple *tuple1 = dynamic_cast<TypeTuple *>(t1))
    {
      if (TypeTuple *tuple2 = dynamic_cast<TypeTuple *>(t2))
      {
        if (tuple1->listtype_->size() != tuple2->listtype_->size())
        {
          return false;
        }

        for (size_t i = 0; i < tuple1->listtype_->size(); i++)
        {
          if (!unify(tuple1->listtype_->at(i), tuple2->listtype_->at(i), subst))
          {
            return false;
          }
        }
        return true;
      }
    }

    if (TypeRecord *record1 = dynamic_cast<TypeRecord *>(t1))
    {
      if (TypeRecord *record2 = dynamic_cast<TypeRecord *>(t2))
      {
        if (record1->listrecordfieldtype_->size() != record2->listrecordfieldtype_->size())
        {
          return false;
        }

        std::map<std::string, Type *> recordMap1;
        std::map<std::string, Type *> recordMap2;

        for (auto field : *(record1->listrecordfieldtype_))
        {
          ARecordFieldType *typedField = dynamic_cast<ARecordFieldType *>(field);
          if (typedField)
          {
            recordMap1[typedField->stellaident_] = typedField->type_;
          }
        }

        for (auto field : *(record2->listrecordfieldtype_))
        {
          ARecordFieldType *typedField = dynamic_cast<ARecordFieldType *>(field);
          if (typedField)
          {
            recordMap2[typedField->stellaident_] = typedField->type_;
          }
        }

        return true;
      }
    }

    if (TypeList *list1 = dynamic_cast<TypeList *>(t1))
    {
      if (TypeList *list2 = dynamic_cast<TypeList *>(t2))
      {
        return unify(list1->type_, list2->type_, subst);
      }
    }

    if (TypeRef *ref1 = dynamic_cast<TypeRef *>(t1))
    {
      if (TypeRef *ref2 = dynamic_cast<TypeRef *>(t2))
      {
        return unify(ref1->type_, ref2->type_, subst);
      }
    }

    if (DeclExceptionType *exc1 = dynamic_cast<DeclExceptionType *>(t1))
    {
      if (DeclExceptionType *exc2 = dynamic_cast<DeclExceptionType *>(t2))
      {
        return unify(exc1->type_, exc2->type_, subst);
      }
    }

    unifyErrorPrinted = true;
    return false;
  }

  void VisitTypeCheck::visitDeclFun(DeclFun *decl_fun)
  {

    // std::cout << "visitDeclFun" << std::endl;

    std::map<std::string, varDetails> variablesCopy = this->variables;

    if (decl_fun->listannotation_)
      decl_fun->listannotation_->accept(this);

    visitStellaIdent(decl_fun->stellaident_);

    if (decl_fun->listparamdecl_)
      decl_fun->listparamdecl_->accept(this);
    std::vector<Type *> listparamdeclCopy = this->getTypeData();

    if (decl_fun->returntype_)
      // std::cout << "Return type before visiting: " << showObj->show(decl_fun->returntype_) << std::endl;
      decl_fun->returntype_->accept(this);

    Type *returntype_Type = this->getReturnType();

    TypeFun *FunctionType = groupFun(listparamdeclCopy, returntype_Type);
    this->addDeclaration(decl_fun->stellaident_, FunctionType, 0);

    if (decl_fun->listdecl_)
      decl_fun->listdecl_->accept(this);

    if (decl_fun->expr_)
    {
      this->setType(returntype_Type);
      decl_fun->expr_->accept(this);
    }
    Type *expr_Type = this->getReturnType();

    if ((std::string)showObj->show(decl_fun->returntype_) == "NoReturnType")
    {
      std::cout << "ERROR_NO_RETURN_TYPE" << std::endl;
      exit(1);
    }

    nullptrCheck(expr_Type, decl_fun->expr_->line_number, decl_fun->expr_->char_number);

    // std::cout << "Expected return type: " << showObj->show(returntype_Type) << std::endl;
    // std::cout << "Actual return type: " << showObj->show(expr_Type) << std::endl;

    expr_Type = normalizeTypeVariables(applySubstitution(expr_Type, globalSubst));
    returntype_Type = normalizeTypeVariables(applySubstitution(returntype_Type, globalSubst));

    // std::cout << "Expected return type(normalized): " << showObj->show(returntype_Type) << std::endl;
    // std::cout << "Actual return type(normalized): " << showObj->show(expr_Type) << std::endl;
    if (!typesCmp(expr_Type, returntype_Type))
    {

      if (dynamic_cast<TypeVar *>(returntype_Type))
      {
        // std::cout << "Unifying declared type variable with inferred type..." << std::endl;
        if (!unify(returntype_Type, expr_Type, globalSubst))
        {
          std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
          exit(1);
        }
        expr_Type = applySubstitution(expr_Type, globalSubst);
        returntype_Type = applySubstitution(returntype_Type, globalSubst);
        if (!typesCmp(expr_Type, returntype_Type))
        {
          std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
          exit(1);
        }
        // std::cout << "Type inference works, auto matches return type." << std::endl;
      }

      else if (dynamic_cast<TypeAuto *>(returntype_Type))
      {
        // std::cout << "Type inference works, auto matches return type." << std::endl;
      }
      else if (dynamic_cast<TypeTuple *>(returntype_Type) && dynamic_cast<TypeTuple *>(expr_Type))
      {
        TypeTuple *retTup = dynamic_cast<TypeTuple *>(returntype_Type);
        TypeTuple *exprTup = dynamic_cast<TypeTuple *>(expr_Type);
        if (retTup->listtype_->size() != exprTup->listtype_->size())
        {
          std::cout << "ERROR_UNEXPECTED_SUBTYPE" << std::endl;
          exit(1);
        }
        bool missingField = false;
        for (size_t i = 0; i < retTup->listtype_->size(); i++)
        {
          Type *expectedElem = (*retTup->listtype_)[i];
          Type *actualElem = (*exprTup->listtype_)[i];
          if (!typesCmp(actualElem, expectedElem))
          {
            if (dynamic_cast<TypeRecord *>(expectedElem) && dynamic_cast<TypeRecord *>(actualElem))
            {
              if (missingFieldError(actualElem, expectedElem))
              {
                missingField = true;
                break;
              }
              else
              {
                std::cout << "ERROR_UNEXPECTED_SUBTYPE" << std::endl;
                exit(1);
              }
            }
            else
            {
              std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
              exit(1);
            }
          }
        }
        if (missingField)
        {
          std::cout << "ERROR_MISSING_RECORD_FIELDS" << std::endl;
          exit(1);
        }
      }

      else if (!unify(expr_Type, returntype_Type, globalSubst))
      {
        if (!unifyErrorPrinted)
        {
          // std::cout << "Unification failed between:\n  - " << showObj->show(expr_Type)
          // << "\n  - " << showObj->show(returntype_Type) << std::endl;
          std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
        }
        exit(1);
      }

      else if (dynamic_cast<TypeFun *>(returntype_Type) && dynamic_cast<TypeFun *>(expr_Type))
      {
        std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
        exit(1);
      }
      else if (dynamic_cast<Abstraction *>(decl_fun->expr_))
      {
        if (dynamic_cast<TypeFun *>(expr_Type) && !dynamic_cast<TypeFun *>(returntype_Type))
        {
          std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
          exit(1);
        }
        else if (!dynamic_cast<TypeFun *>(returntype_Type))
        {
          std::cout << "ERROR_UNEXPECTED_LAMBDA" << std::endl;
          exit(1);
        }
      }
      else if (auto retTup = dynamic_cast<TypeTuple *>(returntype_Type))
      {
        if (auto exprTup = dynamic_cast<TypeTuple *>(expr_Type))
        {
          size_t retCount = retTup->listtype_->size();
          size_t exprCount = exprTup->listtype_->size();
          if (retCount == exprCount)
          {
            std::cout << "ERROR_UNEXPECTED_SUBTYPE" << std::endl;
            exit(1);
          }
          std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
          exit(1);
        }
      }

      else if (dynamic_cast<TypeList *>(returntype_Type) && dynamic_cast<TypeList *>(expr_Type))
      {
        std::cout << "ERROR_UNEXPECTED_SUBTYPE" << std::endl;
        exit(1);
      }
      else if (dynamic_cast<TypeFun *>(returntype_Type) && !dynamic_cast<Abstraction *>(decl_fun->expr_))
      {
        std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
        exit(1);
      }
      else if (dynamic_cast<TypeFun *>(returntype_Type) && dynamic_cast<TypeFun *>(expr_Type))
      {
        if (!typesCmp(expr_Type, returntype_Type))
        {
          std::cout << "ERROR_UNEXPECTED_SUBTYPE" << std::endl;
          exit(1);
        }
      }
      else if (dynamic_cast<TypeFun *>(returntype_Type))
      {
        std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
        exit(1);
      }
      else if (dynamic_cast<TypeTuple *>(returntype_Type) && dynamic_cast<TypeTuple *>(expr_Type))
      {
        std::cout << "ERROR_UNEXPECTED_SUBTYPE" << std::endl;
        exit(1);
      }
      else if (dynamic_cast<Tuple *>(decl_fun->expr_))
      {
        std::cout << "ERROR_UNEXPECTED_TUPLE" << std::endl;
        exit(1);
      }
      else if (dynamic_cast<TypeList *>(returntype_Type) && !dynamic_cast<TypeList *>(expr_Type))
      {
        std::cout << "ERROR_AMBIGUOUS_LIST_TYPE" << std::endl;
        exit(1);
      }
      else if (dynamic_cast<TypeVariant *>(returntype_Type) && dynamic_cast<TypeVariant *>(expr_Type))
      {
        if (extraVariantLabels(expr_Type, returntype_Type))
        {
          std::cout << "ERROR_UNEXPECTED_VARIANT_LABEL" << std::endl;
          exit(1);
        }
        else
        {
          std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
          exit(1);
        }
      }
      else
      {
        std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
        exit(1);
      }
    }

    this->variables.clear();
    variables.insert(variablesCopy.begin(), variablesCopy.end());

    this->addDeclaration(decl_fun->stellaident_, FunctionType, 0);
  }

  void VisitTypeCheck::visitDeclTypeAlias(DeclTypeAlias *decl_type_alias)
  {
    /* Code For DeclTypeAlias Goes Here */

    visitStellaIdent(decl_type_alias->stellaident_);
    if (decl_type_alias->type_)
      decl_type_alias->type_->accept(this);
  }

  Type *exceptionType = nullptr;

  void VisitTypeCheck::visitDeclExceptionType(DeclExceptionType *decl_exception_type)
  {
    if (decl_exception_type->type_)
    {
      decl_exception_type->type_->accept(this);
      exceptionType = this->getReturnType();
    }
    else
    {
      std::cout << "ERROR_EXCEPTION_TYPE_NOT_DECLARED" << std::endl;
      exit(1);
    }
  }

  void VisitTypeCheck::visitDeclExceptionVariant(DeclExceptionVariant *decl_exception_variant)
  {
    /* Code For DeclExceptionVariant Goes Here */

    visitStellaIdent(decl_exception_variant->stellaident_);
    if (decl_exception_variant->type_)
      decl_exception_variant->type_->accept(this);
  }

  void VisitTypeCheck::visitAssign(Assign *assign)
  {
    // std::cout << "visitAssign" << std::endl;
    if (assign->expr_1)
      assign->expr_1->accept(this);
    Type *expr_1Type = this->getReturnType();

    if (assign->expr_2)
      assign->expr_2->accept(this);
    Type *expr_2Type = this->getReturnType();

    TypeRef *refType = dynamic_cast<TypeRef *>(expr_1Type);
    if (!refType)
    {
      std::cout << "ERROR_NOT_A_REFERENCE" << std::endl;
      exit(1);
    }

    Type *expectedType = refType->type_;

    if (dynamic_cast<TypeBottom *>(expr_2Type))
    {
      std::cout << "ERROR_AMBIGUOUS_REFERENCE_TYPE" << std::endl;
      exit(1);
    }

    if (isInvalidSubtype(expr_2Type, expectedType))
    {
      std::cout << "ERROR_UNEXPECTED_SUBTYPE" << std::endl;
      exit(1);
    }

    this->setReturnType(new TypeUnit());
  }

  void VisitTypeCheck::visitRef(Ref *ref)
  {
    if (ref->expr_)
      ref->expr_->accept(this);
    Type *expr_Type = this->getReturnType();

    if (expr_Type == nullptr)
    {
      std::cout << "ERROR_AMBIGUOUS_REFERENCE_TYPE" << std::endl;
      exit(1);
    }

    this->setReturnType(new TypeRef(expr_Type));
  }

  void VisitTypeCheck::visitDeref(Deref *deref)
  {
    if (deref->expr_)
    {
      deref->expr_->accept(this);
      Type *exprType = this->getReturnType();

      if (dynamic_cast<TypeBottom *>(exprType) != nullptr)
      {
        std::cout << "ERROR_AMBIGUOUS_REFERENCE_TYPE" << std::endl;
        exit(1);
      }

      TypeRef *refType = dynamic_cast<TypeRef *>(exprType);
      if (!refType)
      {
        std::cout << "ERROR_NOT_A_REFERENCE" << std::endl;
        exit(1);
      }

      this->setReturnType(refType->type_);
    }
  }

  void VisitTypeCheck::visitPanic(Panic *panic)
  {
    this->setReturnType(new TypeBottom());
  }

  void VisitTypeCheck::visitThrow(Throw *throw_)
  {
    // std::cout << "visitThrow" << std::endl;
    // есть ли глобальный exception
    if (!exceptionType)
    {
      std::cout << "ERROR_EXCEPTION_TYPE_NOT_DECLARED" << std::endl;
      exit(1);
    }

    this->setType(exceptionType);

    if (throw_->expr_)
    {
      throw_->expr_->accept(this);
      Type *exprType = this->getReturnType();

      if (dynamic_cast<TypeVar *>(exceptionType))
      {
        // std::cout << "Exception type is a type variable, unifying with: " << showObj->show(exprType) << std::endl;
        unify(exceptionType, exprType, globalSubst);
        exceptionType = applySubstitution(exceptionType, globalSubst);
        exit(1);
      }

      if (dynamic_cast<TypeAuto *>(exceptionType))
      {
        // std::cout << "Inferring exceptionType as: " << showObj->show(exprType) << std::endl;
        exceptionType = exprType;
        exit(1);
      }
      else
      {
        if (!typesCmp(exprType, exceptionType))
        {
          // std::cout << "exprType: " << showObj->show(exprType) << std::endl;
          // std::cout << "expected exceptionType: " << showObj->show(exceptionType) << std::endl;

          if (isInvalidSubtype(exprType, exceptionType))
          {
            std::cout << "ERROR_UNEXPECTED_SUBTYPE" << std::endl;
          }
          else
          {
            std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
          }
          exit(1);
        }
      }
    }

    this->setReturnType(new TypeBottom());
  }

  void VisitTypeCheck::visitTryCatch(TryCatch *try_catch)
  {

    // std::cout << "visitTryCatch" << std::endl;
    if (!exceptionType)
    {
      std::cout << "ERROR_EXCEPTION_TYPE_NOT_DECLARED" << std::endl;
      exit(1);
    }

    if (try_catch->expr_1)
      try_catch->expr_1->accept(this);
    Type *tryType = this->getReturnType();

    std::map<std::string, varDetails> variablesCopy = variables;
    this->setType(exceptionType);
    if (try_catch->pattern_)
      try_catch->pattern_->accept(this);
    variables = variablesCopy;

    if (try_catch->expr_2)
      try_catch->expr_2->accept(this);
    Type *catchType = this->getReturnType();

    if (!typesCmp(tryType, catchType))
    {
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }

    this->setReturnType(tryType);
  }

  void VisitTypeCheck::visitTryWith(TryWith *try_with)
  {

    // std::cout << "visitTryWith" << std::endl;
    if (!exceptionType)
    {
      std::cout << "ERROR_EXCEPTION_TYPE_NOT_DECLARED" << std::endl;
      exit(1);
    }

    if (try_with->expr_1)
      try_with->expr_1->accept(this);
    Type *tryType = this->getReturnType();

    if (try_with->expr_2)
      try_with->expr_2->accept(this);
    Type *withType = this->getReturnType();

    if (!typesCmp(tryType, withType))
    {
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }

    this->setReturnType(tryType);
  }

  void VisitTypeCheck::visitALocalDecl(ALocalDecl *a_local_decl)
  {
    /* Code For ALocalDecl Goes Here */

    if (a_local_decl->decl_)
      a_local_decl->decl_->accept(this);
  }

  void VisitTypeCheck::visitInlineAnnotation(InlineAnnotation *inline_annotation)
  {
    /* Code For InlineAnnotation Goes Here */
  }

  void VisitTypeCheck::visitAParamDecl(AParamDecl *a_param_decl)
  {
    /* Code For AParamDecl Goes Here */

    visitStellaIdent(a_param_decl->stellaident_);
    if (a_param_decl->type_)
      a_param_decl->type_->accept(this);

    Type *type_Type = this->getReturnType();

    this->addDeclaration(a_param_decl->stellaident_, type_Type, 1);
    this->setReturnType(type_Type);
  }

  void VisitTypeCheck::visitNoReturnType(NoReturnType *no_return_type)
  {
    /* Code For NoReturnType Goes Here */
  }

  void VisitTypeCheck::visitSomeReturnType(SomeReturnType *some_return_type)
  {
    /* Code For SomeReturnType Goes Here */

    if (some_return_type->type_)
      some_return_type->type_->accept(this);
    Type *retType = this->getReturnType();
    this->setReturnType(retType);
  }

  void VisitTypeCheck::visitNoThrowType(NoThrowType *no_throw_type)
  {
    /* Code For NoThrowType Goes Here */
  }

  void VisitTypeCheck::visitSomeThrowType(SomeThrowType *some_throw_type)
  {
    /* Code For SomeThrowType Goes Here */

    if (some_throw_type->listtype_)
      some_throw_type->listtype_->accept(this);
  }

  void VisitTypeCheck::visitTypeFun(TypeFun *type_fun)
  {
    /* Code For TypeFun Goes Here */

    if (type_fun->listtype_)
      type_fun->listtype_->accept(this);
    std::vector<Type *> listparamdeclCopy = this->getTypeData();
    if (type_fun->type_)
      type_fun->type_->accept(this);
    Type *expr_Type = this->getReturnType();

    nullptrCheck(expr_Type, type_fun->line_number, type_fun->char_number);

    TypeFun *FunctionType = groupFun(listparamdeclCopy, expr_Type);

    this->setReturnType(FunctionType);
  }

  void VisitTypeCheck::visitTypeSum(TypeSum *type_sum)
  {
    /* Code For TypeSum Goes Here */

    if (type_sum->type_1)
      type_sum->type_1->accept(this);
    Type *type_1Type = this->getReturnType();
    if (type_sum->type_2)
      type_sum->type_2->accept(this);
    Type *type_2Type = this->getReturnType();

    TypeSum *SumType = new TypeSum(type_1Type, type_2Type);

    this->setReturnType(SumType);
  }

  TypeTuple *groupTuple(std::vector<Type *> Types)
  {
    ListType *ListOfTypes = new ListType();
    for (int i = Types.size() - 1; i >= 0; --i)
      ListOfTypes = consListType(Types[i], ListOfTypes);

    TypeTuple *Result = new TypeTuple(ListOfTypes);

    return Result;
  }

  void VisitTypeCheck::visitTypeTuple(TypeTuple *type_tuple)
  {
    /* Code For TypeTuple Goes Here */

    if (type_tuple->listtype_)
      type_tuple->listtype_->accept(this);
    std::vector<Type *> listparamdeclCopy = this->getTypeData();

    TypeTuple *TupleType = groupTuple(listparamdeclCopy);

    this->setReturnType(TupleType);
  }

  void VisitTypeCheck::visitTypeRec(TypeRec *type_rec)
  {
    /* Code For TypeRec Goes Here */

    visitStellaIdent(type_rec->stellaident_);
    if (type_rec->type_)
      type_rec->type_->accept(this);
  }

  void VisitTypeCheck::visitTypeRecord(TypeRecord *type_record)
  {
    /* Code For TypeRecord Goes Here */
    if (type_record->listrecordfieldtype_)
      type_record->listrecordfieldtype_->accept(this);

    this->setReturnType(type_record);
  }

  void VisitTypeCheck::visitTypeVariant(TypeVariant *type_variant)
  {
    if (type_variant->listvariantfieldtype_)
      type_variant->listvariantfieldtype_->accept(this);

    this->setReturnType(type_variant);
  }

  void VisitTypeCheck::visitTypeList(TypeList *type_list)
  {
    if (type_list->type_)
      type_list->type_->accept(this);
    Type *elemType = this->getReturnType();

    TypeList *listType = new TypeList(elemType);

    this->setReturnType(listType);
  }

  void VisitTypeCheck::visitTypeBool(TypeBool *type_bool)
  {
    /* Code For TypeBool Goes Here */
    this->setReturnType(new TypeBool());
  }

  void VisitTypeCheck::visitTypeNat(TypeNat *type_nat)
  {
    /* Code For TypeNat Goes Here */
    this->setReturnType(new TypeNat());
  }

  void VisitTypeCheck::visitTypeUnit(TypeUnit *type_unit)
  {
    /* Code For TypeUnit Goes Here */
    this->setReturnType(new TypeUnit());
  }

  void VisitTypeCheck::visitTypeTop(TypeTop *type_top)
  {
    /* Code For TypeTop Goes Here */
    this->setReturnType(new TypeTop());
  }

  void VisitTypeCheck::visitTypeBottom(TypeBottom *type_bottom)
  {
    /* Code For TypeBottom Goes Here */
    this->setReturnType(new TypeBottom());
  }

  void VisitTypeCheck::visitTypeRef(TypeRef *type_ref)
  {
    if (type_ref->type_)
      type_ref->type_->accept(this);
    else
    {
      std::cout << "ERROR_AMBIGUOUS_REFERENCE_TYPE" << std::endl;
      exit(1);
    }

    this->setReturnType(type_ref);
  }

  void VisitTypeCheck::defChecker(std::string ID, int line_number)
  {
    if (!this->variables.count(ID))
    {
      std::cout << "ERROR_UNDEFINED_VARIABLE " << /* ID << " at line " << line_number << */ std::endl;
      exit(1);
    }
  }

  void VisitTypeCheck::visitTypeVar(TypeVar *type_var)
  {
    /* Code For TypeVar Goes Here */
    // std::cout << "visitTypeVar" << std::endl;
    // if (type_var->stellaident_ == "auto")
    // {
    //   std::cout << "Converting TypeVar 'auto' to TypeAuto" << std::endl;
    //   this->setReturnType(new TypeAuto());
    //   return;
    // }
    if (type_var->stellaident_ == "auto")
    {
      // std::cout << "Converting TypeVar 'auto' to a fresh type variable" << std::endl;
      this->setReturnType(freshTypeVar());
      return;
    }

    if (this->variables.find(type_var->stellaident_) == this->variables.end())
    {
      std::cout << "ERROR_UNDEFINED_TYPE_VARIABLE" << std::endl;
      // std::cout << "  Current environment:\n";
      for (const auto &pair : this->variables)
        // std::cout << "    " << pair.first << " -> " << showObj->show(pair.second.type) << std::endl;
        exit(1);
    }
    defChecker(type_var->stellaident_, type_var->line_number);

    visitStellaIdent(type_var->stellaident_);

    this->setReturnType(this->variables[type_var->stellaident_].type);
  }

  void VisitTypeCheck::visitAMatchCase(AMatchCase *a_match_case)
  {
    /* Code For AMatchCase Goes Here */

    std::map<std::string, varDetails> variablesCopy;
    variablesCopy.insert(this->variables.begin(), this->variables.end());

    if (a_match_case->pattern_)
      a_match_case->pattern_->accept(this);

    if (a_match_case->expr_)
      a_match_case->expr_->accept(this);
    Type *expr_Type = this->getReturnType();

    nullptrCheck(expr_Type, a_match_case->expr_->line_number, a_match_case->expr_->char_number);

    this->variables.clear();
    variables.insert(variablesCopy.begin(), variablesCopy.end());
    this->setReturnType(expr_Type);
  }

  void VisitTypeCheck::visitNoTyping(NoTyping *no_typing)
  {
  }

  void VisitTypeCheck::visitSomeTyping(SomeTyping *some_typing)
  {
    if (some_typing->type_)
      some_typing->type_->accept(this);
    this->setReturnType(some_typing->type_);
  }

  void VisitTypeCheck::visitNoPatternData(NoPatternData *no_pattern_data)
  {
    /* Code For NoPatternData Goes Here */
  }

  void VisitTypeCheck::visitSomePatternData(SomePatternData *some_pattern_data)
  {
    /* Code For SomePatternData Goes Here */

    if (some_pattern_data->pattern_)
      some_pattern_data->pattern_->accept(this);
  }

  void VisitTypeCheck::visitNoExprData(NoExprData *no_expr_data)
  {
    /* Code For NoExprData Goes Here */
  }

  void VisitTypeCheck::visitSomeExprData(SomeExprData *some_expr_data)
  {
    /* Code For SomeExprData Goes Here */

    if (some_expr_data->expr_)
      some_expr_data->expr_->accept(this);
  }

  void VisitTypeCheck::visitPatternVariant(PatternVariant *pattern_variant)
  {
    visitStellaIdent(pattern_variant->stellaident_);

    Type *expectedType = this->getType();
    TypeVariant *tv = dynamic_cast<TypeVariant *>(expectedType);
    if (!tv)
    {
      std::cout << "ERROR_UNEXPECTED_VARIANT" << std::endl;
      exit(1);
    }

    bool foundLabel = false;
    Type *fieldType = nullptr;
    for (auto field : *(tv->listvariantfieldtype_))
    {
      AVariantFieldType *AFT = (AVariantFieldType *)field;
      if (AFT->stellaident_ == pattern_variant->stellaident_)
      {
        if (auto someTy = dynamic_cast<SomeTyping *>(AFT->optionaltyping_))
        {
          fieldType = someTy->type_;
        }
        else
        {
          fieldType = new TypeUnit();
        }
        foundLabel = true;
        break;
      }
    }
    if (!foundLabel)
    {
      std::cout << "ERROR_UNEXPECTED_PATTERN_FOR_TYPE" << std::endl;
      exit(1);
    }

    if (pattern_variant->patterndata_)
    {
      this->setType(fieldType);
      pattern_variant->patterndata_->accept(this);
      this->removeType();
    }
  }

  void VisitTypeCheck::visitPatternInl(PatternInl *pattern_inl)
  {

    // std::cout << "visitPatternInl" << std::endl;
    Type *exp = this->getType();
    TypeSum *input = dynamic_cast<TypeSum *>(exp);
    if (input == nullptr)
    {
      std::cout << "ERROR_UNEXPECTED_PATTERN_FOR_TYPE" << std::endl;
      exit(1);
    }

    if (input->type_1 == nullptr)
    {
      std::cout << "ERROR_UNEXPECTED_PATTERN_FOR_TYPE" << std::endl;
      exit(1);
    }

    this->setType(input->type_1);

    if (pattern_inl->pattern_)
      pattern_inl->pattern_->accept(this);
  }

  void VisitTypeCheck::visitPatternInr(PatternInr *pattern_inr)
  {

    // std::cout << "visitPatternInr" << std::endl;
    Type *exp = this->getType();
    TypeSum *input = dynamic_cast<TypeSum *>(exp);
    if (input == nullptr)
    {
      std::cout << "ERROR_UNEXPECTED_PATTERN_FOR_TYPE" << std::endl;
      exit(1);
    }

    if (input->type_2 == nullptr)
    {
      std::cout << "ERROR_UNEXPECTED_PATTERN_FOR_TYPE" << std::endl;
      exit(1);
    }

    this->setType(input->type_2);

    if (pattern_inr->pattern_)
      pattern_inr->pattern_->accept(this);
  }

  void VisitTypeCheck::visitPatternTuple(PatternTuple *pattern_tuple)
  {
    /* Code For PatternTuple Goes Here */
    TypeTuple *input = (TypeTuple *)this->getType();
    if (input == nullptr)
    {
      std::cout << "ERROR_UNEXPECTED_PATTERN_FOR_TYPE" << std::endl;
      exit(1);
    }

    if (input->listtype_ == nullptr)
    {
      std::cout << "ERROR_UNEXPECTED_PATTERN_FOR_TYPE" << std::endl;
      exit(1);
    }

    if (pattern_tuple->listpattern_)
      pattern_tuple->listpattern_->accept(this);
  }

  void VisitTypeCheck::visitPatternRecord(PatternRecord *pattern_record)
  {
    Type *input = this->getType();

    TypeRecord *recordType = dynamic_cast<TypeRecord *>(input);

    if (!recordType)
    {
      std::cout << "ERROR_NOT_A_RECORD" << std::endl;
      exit(1);
    }

    if (!recordType->listrecordfieldtype_)
    {
      std::cout << "ERROR_NOT_A_RECORD" << std::endl;
      exit(1);
    }

    if (pattern_record->listlabelledpattern_)
      pattern_record->listlabelledpattern_->accept(this);
  }

  void VisitTypeCheck::visitPatternList(PatternList *pattern_list)
  {
    /* Code For PatternList Goes Here */

    if (pattern_list->listpattern_)
      pattern_list->listpattern_->accept(this);
  }

  void VisitTypeCheck::visitPatternCons(PatternCons *pattern_cons)
  {
    /* Code For PatternCons Goes Here */

    if (pattern_cons->pattern_1)
      pattern_cons->pattern_1->accept(this);
    if (pattern_cons->pattern_2)
      pattern_cons->pattern_2->accept(this);
  }

  void VisitTypeCheck::visitPatternFalse(PatternFalse *pattern_false)
  {
    /* Code For PatternFalse Goes Here */
    Type *input = this->getType();
    if (input == nullptr)
    {
      std::cout << "ERROR_UNEXPECTED_PATTERN_FOR_TYPE" << std::endl;
      exit(1);
    }

    if (!typesCmp(input, new TypeBool()))
    {
      std::cout << "ERROR_UNEXPECTED_PATTERN_FOR_TYPE" << std::endl;
      exit(1);
    }
  }

  void VisitTypeCheck::visitPatternTrue(PatternTrue *pattern_true)
  {
    /* Code For PatternTrue Goes Here */
    Type *input = this->getType();
    if (input == nullptr)
    {
      std::cout << "ERROR_UNEXPECTED_PATTERN_FOR_TYPE" << std::endl;
      exit(1);
    }

    if (!typesCmp(input, new TypeBool()))
    {
      std::cout << "ERROR_UNEXPECTED_PATTERN_FOR_TYPE" << std::endl;
      exit(1);
    }
  }

  void VisitTypeCheck::visitPatternUnit(PatternUnit *pattern_unit)
  {
    /* Code For PatternUnit Goes Here */
    Type *input = this->getType();
    if (input == nullptr)
    {
      std::cout << "ERROR_UNEXPECTED_PATTERN_FOR_TYPE" << std::endl;
      exit(1);
    }

    if (!typesCmp(input, new TypeUnit()))
    {
      std::cout << "ERROR_UNEXPECTED_PATTERN_FOR_TYPE" << std::endl;
      exit(1);
    }
  }

  void VisitTypeCheck::visitPatternInt(PatternInt *pattern_int)
  {
    /* Code For PatternInt Goes Here */
    Type *input = this->getType();
    if (input == nullptr)
    {
      std::cout << "ERROR_UNEXPECTED_PATTERN_FOR_TYPE" << std::endl;
      exit(1);
    }

    if (!typesCmp(input, new TypeNat()))
    {
      std::cout << "ERROR_UNEXPECTED_PATTERN_FOR_TYPE" << std::endl;
      exit(1);
    }

    visitInteger(pattern_int->integer_);
  }

  void VisitTypeCheck::visitPatternSucc(PatternSucc *pattern_succ)
  {
    /* Code For PatternSucc Goes Here */
    Type *input = this->getType();
    if (input == nullptr)
    {
      std::cout << "ERROR_UNEXPECTED_PATTERN_FOR_TYPE" << std::endl;
      exit(1);
    }

    if (!typesCmp(input, new TypeNat()))
    {
      std::cout << "ERROR_UNEXPECTED_PATTERN_FOR_TYPE" << std::endl;
      exit(1);
    }

    if (pattern_succ->pattern_)
      pattern_succ->pattern_->accept(this);
  }

  bool isTypeFun(Type *type1)
  {
    auto showObj = new ShowAbsyn();
    std::string type1Str = showObj->show(type1);
    return type1Str.substr(0, 8) == "(TypeFun";
  }

  void VisitTypeCheck::visitPatternVar(PatternVar *pattern_var)
  {
    // std::cout << "visitPatternVar" << std::endl;
    Type *input = this->getType();
    if (input == nullptr)
    {
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }

    visitStellaIdent(pattern_var->stellaident_);

    if (this->variables.count(pattern_var->stellaident_) == 0)
    {
      this->addDeclaration(pattern_var->stellaident_, input, 0);
    }
    else
    {
      Type *declaredType = this->variables[pattern_var->stellaident_].type;
      if (!typesCmp(declaredType, input))
      {
        if (isTypeFun(input) && !isTypeFun(declaredType))
        {
          std::cout << "ERROR_NOT_A_FUNCTION" << std::endl;
        }
        else
        {
          std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
        }
        exit(1);
      }
    }
  }

  void VisitTypeCheck::visitALabelledPattern(ALabelledPattern *a_labelled_pattern)
  {
    Type *input = this->getType();
    if (!input)
    {
      std::cout << "ERROR_UNEXPECTED_RECORD" << std::endl;
      exit(1);
    }
    this->setType(input);
    visitStellaIdent(a_labelled_pattern->stellaident_);
    if (a_labelled_pattern->pattern_)
      a_labelled_pattern->pattern_->accept(this);
  }

  void VisitTypeCheck::visitABinding(ABinding *a_binding)
  {
    /* Code For ABinding Goes Here */

    visitStellaIdent(a_binding->stellaident_);
    if (a_binding->expr_)
      a_binding->expr_->accept(this);
    Type *expr_Type = this->getReturnType();

    nullptrCheck(expr_Type, a_binding->expr_->line_number, a_binding->expr_->char_number);

    this->setReturnType(expr_Type);
  }

  void VisitTypeCheck::visitSequence(Sequence *sequence)
  {
    // std::cout << "visitSequence" << std::endl;

    if (sequence->expr_1)
      sequence->expr_1->accept(this);

    Type *expr_1Type = this->getReturnType();

    nullptrCheck(expr_1Type, sequence->expr_1->line_number, sequence->expr_1->char_number);

    if (!typesCmp(expr_1Type, new TypeUnit()))
    {
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }

    if (sequence->expr_2)
      sequence->expr_2->accept(this);

    Type *expr_2Type = this->getReturnType();

    nullptrCheck(expr_2Type, sequence->expr_2->line_number, sequence->expr_2->char_number);

    this->setReturnType(expr_2Type);
  }

  void VisitTypeCheck::visitIf(If *if_)
  {
    // std::cout << "visitIf" << std::endl;
    if (if_->expr_1)
      if_->expr_1->accept(this);
    Type *expr_1Type = this->getReturnType();

    nullptrCheck(expr_1Type, if_->expr_1->line_number, if_->expr_1->char_number);

    // std::cout << "Condition type before unification: " << showObj->show(expr_1Type) << std::endl;

    Type *boolType = new TypeBool();
    if (!typesCmp(expr_1Type, boolType))
    {
      if (!unify(expr_1Type, boolType, globalSubst))
      {
        std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
        exit(1);
      }
      expr_1Type = applySubstitution(expr_1Type, globalSubst);
    }
    // std::cout << "Condition type after unification: " << showObj->show(expr_1Type) << std::endl;

    if (!typesCmp(expr_1Type, boolType))
    {
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }

    Type *expectedType = this->getType();

    this->setType(expectedType);
    if (if_->expr_2)
    {
      if (dynamic_cast<Throw *>(if_->expr_2))
      {
        std::cout << "ERROR_AMBIGUOUS_THROW_TYPE" << std::endl;
        exit(1);
      }
      if_->expr_2->accept(this);
    }
    Type *expr_2Type = this->getReturnType();

    this->setType(expectedType);
    if (if_->expr_3)
    {
      if (dynamic_cast<Throw *>(if_->expr_3))
      {
        std::cout << "ERROR_AMBIGUOUS_THROW_TYPE" << std::endl;
        exit(1);
      }
      if_->expr_3->accept(this);
    }
    Type *expr_3Type = this->getReturnType();

    bool isExpr2Sum = dynamic_cast<TypeSum *>(expr_2Type) != nullptr;
    bool isExpr3Sum = dynamic_cast<TypeSum *>(expr_3Type) != nullptr;
    if (isExpr2Sum != isExpr3Sum)
    {
      std::cout << "ERROR_UNEXPECTED_INJECTION" << std::endl;
      exit(1);
    }

    if (!typesCmp(expr_2Type, expr_3Type) && !typesCmp(expr_3Type, expr_2Type))
    {
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }

    if (!typesCmp(expr_2Type, new TypeBottom()))
    {
      expr_2Type = expr_3Type;
    }

    this->setReturnType(expr_2Type);
  }

  void VisitTypeCheck::visitLet(Let *let) // ПОФИКСИТЬ
  {

    std::map<std::string, varDetails> originalVariables = this->variables;

    if (let->listpatternbinding_)
    {
      let->listpatternbinding_->accept(this);
    }

    if (let->expr_)
    {
      let->expr_->accept(this);
      Type *bodyType = this->getReturnType();

      TypeRef *refType = dynamic_cast<TypeRef *>(bodyType);
      if (refType && refType->type_ == nullptr)
      {
        std::cout << "ERROR_AMBIGUOUS_REFERENCE_TYPE" << std::endl;
        exit(1);
      }

      this->setReturnType(bodyType);
    }

    this->variables = originalVariables;
  }

  void VisitTypeCheck::visitLetRec(LetRec *let_rec)
  {
    /* Code For LetRec Goes Here */

    if (let_rec->listpatternbinding_)
      let_rec->listpatternbinding_->accept(this);
    if (let_rec->expr_)
      let_rec->expr_->accept(this);
  }

  void VisitTypeCheck::visitLessThan(LessThan *less_than)
  {
    /* Code For LessThan Goes Here */

    if (less_than->expr_1)
      less_than->expr_1->accept(this);
    if (less_than->expr_2)
      less_than->expr_2->accept(this);
  }

  void VisitTypeCheck::visitLessThanOrEqual(LessThanOrEqual *less_than_or_equal)
  {
    /* Code For LessThanOrEqual Goes Here */

    if (less_than_or_equal->expr_1)
      less_than_or_equal->expr_1->accept(this);
    if (less_than_or_equal->expr_2)
      less_than_or_equal->expr_2->accept(this);
  }

  void VisitTypeCheck::visitGreaterThan(GreaterThan *greater_than)
  {
    /* Code For GreaterThan Goes Here */

    if (greater_than->expr_1)
      greater_than->expr_1->accept(this);
    if (greater_than->expr_2)
      greater_than->expr_2->accept(this);
  }

  void VisitTypeCheck::visitGreaterThanOrEqual(GreaterThanOrEqual *greater_than_or_equal)
  {
    /* Code For GreaterThanOrEqual Goes Here */

    if (greater_than_or_equal->expr_1)
      greater_than_or_equal->expr_1->accept(this);
    if (greater_than_or_equal->expr_2)
      greater_than_or_equal->expr_2->accept(this);
  }

  void VisitTypeCheck::visitEqual(Equal *equal)
  {
    /* Code For Equal Goes Here */

    if (equal->expr_1)
      equal->expr_1->accept(this);
    if (equal->expr_2)
      equal->expr_2->accept(this);
  }

  void VisitTypeCheck::visitNotEqual(NotEqual *not_equal)
  {
    /* Code For NotEqual Goes Here */

    if (not_equal->expr_1)
      not_equal->expr_1->accept(this);
    if (not_equal->expr_2)
      not_equal->expr_2->accept(this);
  }

  void VisitTypeCheck::visitTypeAsc(TypeAsc *type_asc)
  {
    // std::cout << "visitTypeAsc" << std::endl;
    if (type_asc->type_)
    {
      type_asc->type_->accept(this);
      Type *ascribedType = this->getReturnType();
      this->setType(ascribedType);
    }

    if (type_asc->expr_)
    {
      type_asc->expr_->accept(this);
      Type *exprType = this->getReturnType();

      if (!typesCmp(exprType, this->getType()))
      {
        std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
        exit(1);
      }
    }

    this->setReturnType(this->getType());
  }

  void VisitTypeCheck::visitTypeCast(TypeCast *type_cast)
  {
    // std::cout << "visitTypeCast" << std::endl;

    if (type_cast->expr_)
      type_cast->expr_->accept(this);
    Type *exprType = this->getReturnType();

    if (type_cast->type_)
      type_cast->type_->accept(this);
    Type *targetType = this->getReturnType();

    if (!typesCmp(exprType, targetType) && !typesCmp(targetType, exprType))
    {
      std::cout << "ERROR_UNEXPECTED_SUBTYPE" << std::endl;
      exit(1);
    }

    this->setReturnType(targetType);
  }

  void VisitTypeCheck::visitAbstraction(Abstraction *abstraction)
  {

    // std::cout << "visitAbstraction" << std::endl;
    std::map<std::string, varDetails> variablesCopy;
    variablesCopy.insert(this->variables.begin(), this->variables.end());

    if (abstraction->listparamdecl_)
      abstraction->listparamdecl_->accept(this);
    std::vector<Type *> listparamdeclCopy = this->getTypeData();

    bool typeFlag = typeIsInherited;
    if (this->getType() != nullptr)
    {
      typeIsInherited = true;
    }

    if (abstraction->expr_)
      abstraction->expr_->accept(this);
    Type *expr_Type = this->getReturnType();

    nullptrCheck(expr_Type, abstraction->expr_->line_number, abstraction->expr_->char_number);

    if (dynamic_cast<TypeBottom *>(expr_Type))
    {
      Type *expectedReturnType = this->getType();
      if (!expectedReturnType || !dynamic_cast<TypeBottom *>(expectedReturnType))
      {
        std::cout << "ERROR_AMBIGUOUS_PANIC_TYPE" << std::endl;
        exit(1);
      }
    }

    TypeFun *FunctionType = groupFun(listparamdeclCopy, expr_Type);

    this->variables.clear();
    variables.insert(variablesCopy.begin(), variablesCopy.end());

    typeIsInherited = typeFlag;

    this->setReturnType(FunctionType);
  }

  bool inlInrCheck(ListMatchCase *ListMatchCase)
  {
    bool inr = false;
    auto showObj = new ShowAbsyn();
    bool inl = false;
    for (ListMatchCase::iterator it = ListMatchCase->begin(); it != ListMatchCase->end(); ++it)
    {
      AMatchCase *AMCObj = (AMatchCase *)*it;
      std::string AMCObjStr = showObj->show(AMCObj->pattern_);
      if (AMCObjStr.substr(0, 11) == "(PatternInr")
      {
        inr = true;
      }
      if (AMCObjStr.substr(0, 11) == "(PatternInl")
      {
        inl = true;
      }
    }
    return (inr != inl);
  }

  void VisitTypeCheck::visitVariant(Variant *variant)
  {
    // std::cout << "visitVariant" << std::endl;
    visitStellaIdent(variant->stellaident_);

    Type *valueType = nullptr;
    if (variant->exprdata_)
    {
      variant->exprdata_->accept(this);
      valueType = this->getReturnType();
    }
    else
    {
      valueType = new TypeUnit();
    }

    Type *expectedType = this->getType();
    if (!expectedType)
    {
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }

    TypeVariant *tv = dynamic_cast<TypeVariant *>(expectedType);
    if (!tv)
    {
      std::cout << "ERROR_AMBIGUOUS_VARIANT_TYPE" << std::endl;
      exit(1);
    }

    // проверяем есть ли label, который дан в expression, в expected variant type
    bool foundLabel = false;
    for (auto field : *(tv->listvariantfieldtype_))
    {
      AVariantFieldType *AFT = static_cast<AVariantFieldType *>(field);
      if (AFT->stellaident_ == variant->stellaident_)
      {
        Type *declaredType = nullptr;
        if (auto someTy = dynamic_cast<SomeTyping *>(AFT->optionaltyping_))
        {
          declaredType = someTy->type_;
        }
        else
        {
          declaredType = new TypeUnit();
        }

        if (!typesCmp(valueType, declaredType))
        {
          std::cout << "ERROR_UNEXPECTED_SUBTYPE" << std::endl;
          exit(1);
        }

        foundLabel = true;
        break;
      }
    }
    if (!foundLabel)
    {
      std::cout << "ERROR_UNEXPECTED_VARIANT_LABEL" << std::endl;
      exit(1);
    }

    this->setReturnType(expectedType);
  }

  void VisitTypeCheck::visitMatch(Match *match)
  {

    // std::cout << "visitMatch" << std::endl;
    match->expr_->accept(this);
    Type *exprType = this->getReturnType();

    // std::cout << "exprType " << showObj->show(exprType) << std::endl;

    Type *contextExpected = this->getType();

    if (!dynamic_cast<TypeVariant *>(exprType))
    {
      if (!dynamic_cast<TypeVariant *>(contextExpected))
      {
        std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      }
      else
      {
        std::cout << "ERROR_UNEXPECTED_PATTERN_FOR_TYPE" << std::endl;
      }
      exit(1);
    }
    this->setType(exprType);
    if (match->listmatchcase_)
      match->listmatchcase_->accept(this);
    std::vector<Type *> casesList = this->getTypeData();
    this->removeType();

    TypeVariant *tv = dynamic_cast<TypeVariant *>(exprType);
    std::set<std::string> neededLabels;
    if (tv)
    {
      for (auto field : *(tv->listvariantfieldtype_))
      {
        AVariantFieldType *AFT = (AVariantFieldType *)field;
        neededLabels.insert(AFT->stellaident_);
      }
    }

    std::set<std::string> matchedLabels;
    if (match->listmatchcase_)
    {
      for (auto matchCase : *(match->listmatchcase_))
      {
        AMatchCase *amc = dynamic_cast<AMatchCase *>(matchCase);
        if (amc)
        {
          PatternVariant *pvariant = dynamic_cast<PatternVariant *>(amc->pattern_);
          if (pvariant)
          {
            matchedLabels.insert(pvariant->stellaident_);
          }
        }
      }
    }

    if (tv && matchedLabels.size() < neededLabels.size())
    {
      std::cout << "ERROR_NONEXHAUSTIVE_MATCH_PATTERNS" << std::endl;
      exit(1);
    }

    if (casesList.empty())
    {
      std::cout << "ERROR_ILLEGAL_EMPTY_MATCHING" << std::endl;
      exit(1);
    }

    Type *expectedReturnType = casesList[0];
    for (size_t i = 1; i < casesList.size(); ++i)
    {
      if (!typesCmp(casesList[i], expectedReturnType))
      {
        std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
        exit(1);
      }
    }

    this->setReturnType(expectedReturnType);
  }

  void VisitTypeCheck::visitList(List *list)
  {
    // std::cout << "visitList" << std::endl;

    std::vector<Type *> elemTypes;
    if (list->listexpr_)
    {
      list->listexpr_->accept(this);
      elemTypes = this->getTypeData();
    }

    if (!elemTypes.empty())
    {
      Type *firstElemType = elemTypes[0];
      for (size_t i = 1; i < elemTypes.size(); ++i)
      {
        // std::cout << "firstElemType: " << showObj->show(firstElemType)
        //           << " elemTypes[i]: " << showObj->show(elemTypes[i]) << std::endl;

        if (!unify(firstElemType, elemTypes[i], globalSubst))
        {
          std::cout << "ERROR_UNEXPECTED_SUBTYPE" << std::endl;
          exit(1);
        }
      }

      TypeList *listType = new TypeList(firstElemType);
      this->setReturnType(listType);

      Type *expectedType = this->getType();
      if (expectedType && !dynamic_cast<TypeList *>(expectedType))
      {
        std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
        exit(1);
      }

      return;
    }

    Type *exp = this->getType();
    if (exp != nullptr)
    {
      TypeList *expList = dynamic_cast<TypeList *>(exp);
      if (expList != nullptr)
      {
        TypeList *listType = new TypeList(expList->type_);
        this->setReturnType(listType);
        return;
      }
      else
      {
        std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
        exit(1);
      }
    }

    std::cout << "ERROR_AMBIGUOUS_LIST_TYPE" << std::endl;
    exit(1);
  }

  void VisitTypeCheck::visitAdd(Add *add)
  {
    /* Code For Add Goes Here */

    if (add->expr_1)
      add->expr_1->accept(this);
    if (add->expr_2)
      add->expr_2->accept(this);
  }

  void VisitTypeCheck::visitSubtract(Subtract *subtract)
  {
    /* Code For Subtract Goes Here */

    if (subtract->expr_1)
      subtract->expr_1->accept(this);
    if (subtract->expr_2)
      subtract->expr_2->accept(this);
  }

  void VisitTypeCheck::visitLogicOr(LogicOr *logic_or)
  {
    /* Code For LogicOr Goes Here */

    if (logic_or->expr_1)
      logic_or->expr_1->accept(this);
    if (logic_or->expr_2)
      logic_or->expr_2->accept(this);
  }

  void VisitTypeCheck::visitMultiply(Multiply *multiply)
  {
    /* Code For Multiply Goes Here */

    if (multiply->expr_1)
      multiply->expr_1->accept(this);
    if (multiply->expr_2)
      multiply->expr_2->accept(this);
  }

  void VisitTypeCheck::visitDivide(Divide *divide)
  {
    /* Code For Divide Goes Here */

    if (divide->expr_1)
      divide->expr_1->accept(this);
    if (divide->expr_2)
      divide->expr_2->accept(this);
  }

  void VisitTypeCheck::visitLogicAnd(LogicAnd *logic_and)
  {
    /* Code For LogicAnd Goes Here */

    if (logic_and->expr_1)
      logic_and->expr_1->accept(this);
    if (logic_and->expr_2)
      logic_and->expr_2->accept(this);
  }

  void VisitTypeCheck::visitApplication(Application *application)
  {
    // std::cout << "visitApplication" << std::endl;
    if (application->expr_)
      application->expr_->accept(this);
    Type *expr_Type = this->getReturnType();

    Panic *maybePanic = dynamic_cast<Panic *>(application->expr_);
    if (maybePanic)
    {
      if (!application->listexpr_ || application->listexpr_->size() != 1)
      {
        std::cout << "ERROR_INCORRECT_NUMBER_OF_ARGUMENTS" << std::endl;
        exit(1);
      }

      application->listexpr_->at(0)->accept(this);
      Type *argType = this->getReturnType();

      if (!typesCmp(argType, new TypeNat()))
      {
        std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
        exit(1);
      }

      this->setReturnType(new TypeBottom());
      return;
    }

    nullptrCheck(expr_Type, application->expr_->line_number, application->expr_->char_number);
    Type *contextExpected = this->getType();

    if (contextExpected != nullptr)
    {
      // std::cout << "contextExpected is " << showObj->show(contextExpected) << std::endl;
    }
    else
    {
      // std::cout << "contextExpected is null" << std::endl;
    }
    if (!isTypeFun(expr_Type))
    {
      if (contextExpected != nullptr &&
          (isTypeFun(contextExpected) || dynamic_cast<TypeVar *>(contextExpected) != nullptr))
      {
        std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      }
      else
      {
        std::cout << "ERROR_NOT_A_FUNCTION" << std::endl;
      }
      exit(1);
    }

    TypeFun *expr_TypeFun = (TypeFun *)expr_Type;

    std::vector<Type *> paramTypes;
    for (auto it = expr_TypeFun->listtype_->begin(); it != expr_TypeFun->listtype_->end(); ++it)
    {
      paramTypes.push_back(*it);
    }

    ListExpr *args = application->listexpr_;
    if (!args)
      args = new ListExpr();

    if (args->size() != paramTypes.size())
    {
      std::cout << "ERROR_INCORRECT_NUMBER_OF_ARGUMENTS" << std::endl;
      exit(1);
    }

    std::vector<Type *> argTypes;
    for (size_t i = 0; i < paramTypes.size(); ++i)
    {
      Type *expectedType = paramTypes[i];

      this->setType(expectedType);
      args->at(i)->accept(this);
      Type *argType = this->getReturnType();
      this->removeType();

      // std::cout << "argType before normalization is " << showObj->show(argType) << std::endl;
      // std::cout << "expectedType before normalization is " << showObj->show(expectedType) << std::endl;

      if (!unify(expectedType, argType, globalSubst))
      {
        std::cout << "ERROR_UNEXPECTED_TYPE_FOR_PARAMETER" << std::endl;
        exit(1);
      }
      Type *normArg = normalizeTypeVariables(applySubstitution(expectedType, globalSubst));
      Type *normExpected = normalizeTypeVariables(applySubstitution(argType, globalSubst));

      // std::cout << "argType (normalized) is " << showObj->show(normArg) << std::endl;
      // std::cout << "expectedType (normalized) is " << showObj->show(normExpected) << std::endl;

      if (!typesCmp(normArg, normExpected))
      {
        if (dynamic_cast<TypeFun *>(normArg) && dynamic_cast<TypeFun *>(normExpected))
          std::cout << "ERROR_UNEXPECTED_SUBTYPE" << std::endl;
        else
          std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
        exit(1);
      }

      if (!typesCmp(normArg, normExpected))
      {
        std::cout << "ERROR_UNEXPECTED_TYPE_FOR_PARAMETER" << std::endl;
        exit(1);
      }

      argTypes.push_back(normArg);
    }

    for (size_t i = 0; i < argTypes.size(); ++i)
    {
      if (dynamic_cast<ConstMemory *>(args->at(i)) != nullptr)
      {
        if (!dynamic_cast<TypeRef *>(argTypes[i]))
        {
          std::cout << "ERROR_UNEXPECTED_MEMORY_ADDRESS" << std::endl;
          exit(1);
        }
      }
      if (dynamic_cast<TypeRecord *>(argTypes[i]) != nullptr &&
          dynamic_cast<TypeRecord *>(paramTypes[i]) == nullptr)
      {
        std::cout << "ERROR_UNEXPECTED_RECORD" << std::endl;
        exit(1);
      }

      if (auto expectedTuple = dynamic_cast<TypeTuple *>(paramTypes[i]))
      {
        auto givenTuple = dynamic_cast<TypeTuple *>(argTypes[i]);
        if (!givenTuple || givenTuple->listtype_->size() != expectedTuple->listtype_->size())
        {
          std::cout << "ERROR_UNEXPECTED_SUBTYPE" << std::endl;
          exit(1);
        }
        for (size_t j = 0; j < expectedTuple->listtype_->size(); j++)
        {
          if (!typesCmp(givenTuple->listtype_->at(j), expectedTuple->listtype_->at(j)))
          {
            std::cout << "ERROR_UNEXPECTED_TYPE_FOR_PARAMETER" << std::endl;
            exit(1);
          }
        }
      }

      if (auto expectedRecord = dynamic_cast<TypeRecord *>(paramTypes[i]))
      {
        auto givenRecord = dynamic_cast<TypeRecord *>(argTypes[i]);
        if (!givenRecord)
        {
          std::cout << "ERROR_UNEXPECTED_TYPE_FOR_PARAMETER" << std::endl;
          exit(1);
        }

        if (missingFieldError(givenRecord, expectedRecord))
        {
          std::cout << "ERROR_MISSING_RECORD_FIELDS" << std::endl;
          exit(1);
        }
      }

      if (auto expectedVariant = dynamic_cast<TypeVariant *>(paramTypes[i]))
      {
        auto givenVariant = dynamic_cast<TypeVariant *>(argTypes[i]);
        if (!givenVariant)
        {
          std::cout << "ERROR_UNEXPECTED_TYPE_FOR_PARAMETER" << std::endl;
          exit(1);
        }

        if (extraVariantLabels(givenVariant, expectedVariant))
        {
          std::cout << "ERROR_UNEXPECTED_VARIANT_LABEL" << std::endl;
          exit(1);
        }
      }

      if (auto expectedList = dynamic_cast<TypeList *>(paramTypes[i]))
      {
        auto givenList = dynamic_cast<TypeList *>(argTypes[i]);
        if (!givenList)
        {
          std::cout << "ERROR_AMBIGUOUS_LIST_TYPE" << std::endl;
          exit(1);
        }

        if (!typesCmp(givenList->type_, expectedList->type_))
        {
          std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
          exit(1);
        }
      }

      if (auto expectedRef = dynamic_cast<TypeRef *>(paramTypes[i]))
      {
        auto givenRef = dynamic_cast<TypeRef *>(argTypes[i]);
        if (!givenRef)
        {
          std::cout << "ERROR_UNEXPECTED_TYPE_FOR_PARAMETER" << std::endl;
          exit(1);
        }

        if (!typesCmp(givenRef->type_, expectedRef->type_))
        {
          std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
          exit(1);
        }
      }
    }

    if (contextExpected != nullptr)
    {
      if (isTypeFun(contextExpected))
      {
        Type *resultType = normalizeTypeVariables(applySubstitution(expr_TypeFun->type_, globalSubst));
        Type *normExpected = normalizeTypeVariables(contextExpected);
        // std::cout << "resultType is " << showObj->show(resultType) << std::endl;
        // std::cout << "normExpected is " << showObj->show(normExpected) << std::endl;
        if (!typesCmp(resultType, normExpected))
        {
          std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
          exit(1);
        }
      }
    }

    this->setReturnType(expr_TypeFun->type_);
  }

  void VisitTypeCheck::visitDotRecord(DotRecord *dot_record)
  {

    std::cout << "visitDotRecord" << std::endl;
    if (dot_record->expr_)
      dot_record->expr_->accept(this);

    Type *exprType = this->getReturnType();

    TypeRecord *returnRecord = dynamic_cast<TypeRecord *>(exprType);

    if (!returnRecord)
    {
      std::cout << "ERROR_NOT_A_RECORD" << std::endl;
      exit(1);
    }

    if (!returnRecord->listrecordfieldtype_)
    {
      std::cout << "ERROR_NOT_A_RECORD" << std::endl;
      exit(1);
    }

    visitStellaIdent(dot_record->stellaident_);

    Type *constructType = nullptr;

    for (ListRecordFieldType::iterator it = returnRecord->listrecordfieldtype_->begin();
         it != returnRecord->listrecordfieldtype_->end();
         ++it)
    {
      ARecordFieldType *ARFT = (ARecordFieldType *)(*it);
      if (ARFT->stellaident_ == dot_record->stellaident_)
      {
        constructType = ARFT->type_;
        break;
      }
    }

    if (!constructType)
    {
      std::cout << "ERROR_MISSING_RECORD_FIELDS" << std::endl;
      exit(1);
    }

    this->setReturnType(constructType);
  }

  void VisitTypeCheck::visitDotTuple(DotTuple *dot_tuple)
  {
    /* Code For DotTuple Goes Here */

    if (dot_tuple->expr_)
      dot_tuple->expr_->accept(this);

    TypeTuple *returnTuple = (TypeTuple *)this->getReturnType();

    if (returnTuple == nullptr || returnTuple->listtype_ == nullptr)
    {
      std::cout << "ERROR_NOT_A_TUPLE" << std::endl;
      exit(1);
    }
    std::vector<Type *> tupleList;
    for (ListType::iterator it = returnTuple->listtype_->begin(); it != returnTuple->listtype_->end(); ++it)
    {
      tupleList.push_back(*it);
    }

    visitInteger(dot_tuple->integer_);

    if (dot_tuple->integer_ > tupleList.size())
    {
      std::cout << "ERROR_TUPLE_INDEX_OUT_OF_BOUNDS" << dot_tuple->integer_ << std::endl;
      exit(1);
    }

    this->setReturnType(tupleList[dot_tuple->integer_ - 1]);
  }

  void VisitTypeCheck::visitTuple(Tuple *tuple)
  {
    /* Code For Tuple Goes Here */

    if (tuple->listexpr_)
      tuple->listexpr_->accept(this);

    std::vector<Type *> listparamdeclCopy = this->getTypeData();

    TypeTuple *TupleType = groupTuple(listparamdeclCopy);

    this->setReturnType(TupleType);
  }

  void VisitTypeCheck::visitRecord(Record *record)
  {
    // std::cout << "visitRecord" << std::endl;
    if (record->listbinding_)
      record->listbinding_->accept(this);
    std::vector<Type *> listbindingCopy = this->getTypeData();

    ListRecordFieldType *returnTypeList = new ListRecordFieldType();
    std::unordered_set<std::string> fieldNames;

    int j = listbindingCopy.size() - 1;
    for (ListBinding::iterator it = record->listbinding_->end() - 1;
         it != record->listbinding_->begin() - 1;
         --it, --j)
    {
      ABinding *AB = (ABinding *)(*it);
      if (fieldNames.find(AB->stellaident_) != fieldNames.end()) // проверка на дубликат
      {
        std::cout << "ERROR_UNEXPECTED_RECORD_FIELDS" << std::endl;
        exit(1);
      }
      fieldNames.insert(AB->stellaident_);
      returnTypeList = consListRecordFieldType(new ARecordFieldType(AB->stellaident_, listbindingCopy[j]), returnTypeList);
    }

    TypeRecord *returnType = new TypeRecord(returnTypeList);
    this->setReturnType(returnType);
  }

  void VisitTypeCheck::visitConsList(ConsList *cons_list)
  {
    // std::cout << "visitConsList" << std::endl;
    if (cons_list->expr_1)
      cons_list->expr_1->accept(this);
    Type *headType = this->getReturnType();

    this->setType(new TypeList(headType));

    if (cons_list->expr_2)
      cons_list->expr_2->accept(this);
    Type *tailType = this->getReturnType();

    TypeList *tailListType = dynamic_cast<TypeList *>(tailType);
    if (tailListType == nullptr)
    {
      std::cout << "ERROR_NOT_A_LIST" << std::endl;
      exit(1);
    }

    if (!typesCmp(headType, tailListType->type_))
    {
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }

    this->setReturnType(tailType);
  }

  void VisitTypeCheck::visitHead(Head *head)
  {
    if (head->expr_)
      head->expr_->accept(this);
    Type *t = this->getReturnType();

    TypeList *listType = dynamic_cast<TypeList *>(t);
    if (listType == nullptr)
    {
      std::cout << "ERROR_NOT_A_LIST" << std::endl;
      exit(1);
    }

    this->setReturnType(listType->type_);
  }

  void VisitTypeCheck::visitIsEmpty(IsEmpty *is_empty)
  {
    Type *expectedListType = new TypeList(new TypeTop());
    this->setType(expectedListType);

    if (is_empty->expr_)
    {
      is_empty->expr_->accept(this);
    }

    Type *argType = this->getReturnType();
    this->removeType();

    if (dynamic_cast<TypeBottom *>(argType) != nullptr)
    {
      if (dynamic_cast<Throw *>(is_empty->expr_))
      {
        std::cout << "ERROR_AMBIGUOUS_THROW_TYPE" << std::endl;
        exit(1);
      }
      else if (dynamic_cast<Panic *>(is_empty->expr_))
      {
        std::cout << "ERROR_AMBIGUOUS_PANIC_TYPE" << std::endl;
        exit(1);
      }
    }

    TypeList *listType = dynamic_cast<TypeList *>(argType);
    if (!listType)
    {
      std::cout << "ERROR_NOT_A_LIST" << std::endl;
      exit(1);
    }

    this->setReturnType(new TypeBool());
  }

  void VisitTypeCheck::visitTail(Tail *tail)
  {
    if (tail->expr_)
      tail->expr_->accept(this);
    Type *t = this->getReturnType();

    TypeList *listType = dynamic_cast<TypeList *>(t);
    if (listType == nullptr)
    {
      std::cout << "ERROR_NOT_A_LIST" << std::endl;
      exit(1);
    }

    TypeList *resultType = new TypeList(listType->type_);
    this->setReturnType(resultType);
  }

  void VisitTypeCheck::visitInl(Inl *inl)
  {
    // std::cout << "visitInl" << std::endl;

    if (inl->expr_)
      inl->expr_->accept(this);
    Type *exprType = this->getReturnType();

    Type *contextType = this->getType();
    if (!contextType)
    {

      TypeSum *sum = new TypeSum(exprType, new TypeBottom());
      this->setReturnType(sum);
      return;
    }

    // std::cout << "contextType " << showObj->show(contextType) << std::endl;

    Substitution subst;
    Type *expectedType = new TypeSum(new TypeVar("?T"), new TypeVar("?T2"));

    if (!unify(contextType, expectedType, subst))
    {
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }

    TypeSum *expectedSum = dynamic_cast<TypeSum *>(contextType);
    if (!expectedSum)
    {
      std::cout << "ERROR_UNEXPECTED_PATTERN_FOR_TYPE" << std::endl;
      exit(1);
    }

    if (!typesCmp(exprType, expectedSum->type_1))
    {
      if (isInvalidSubtype(exprType, expectedSum->type_1))
      {
        std::cout << "ERROR_UNEXPECTED_SUBTYPE" << std::endl;
      }
      else
      {
        if (typeIsInherited)
        {
          std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
        }
        else
        {
          std::cout << "ERROR_UNEXPECTED_SUBTYPE" << std::endl;
        }
      }
      exit(1);
    }

    this->setReturnType(contextType);
  }

  void VisitTypeCheck::visitInr(Inr *inr)
  {
    // std::cout << "visitInr" << std::endl;

    if (inr->expr_)
      inr->expr_->accept(this);
    Type *exprType = this->getReturnType();

    Type *contextType = this->getType();
    if (!contextType)
    {
      TypeSum *sum = new TypeSum(new TypeBottom(), exprType);
      this->setReturnType(sum);
      return;
    }

    TypeSum *expectedSum = dynamic_cast<TypeSum *>(contextType);
    if (!expectedSum)
    {
      std::cout << "ERROR_AMBIGUOUS_SUM_TYPE" << std::endl;
      exit(1);
    }

    if (!typesCmp(exprType, expectedSum->type_2))
    {
      // std::cout << "exprType: " << showObj->show(exprType) << std::endl;
      // std::cout << "expectedSum->type_2: " << showObj->show(expectedSum->type_2) << std::endl;

      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }

    this->setReturnType(contextType);
  }

  void VisitTypeCheck::visitSucc(Succ *succ)
  {
    /* Code For Succ Goes Here */
    // std::cout << "visitSucc" << std::endl;
    if (succ->expr_)
      succ->expr_->accept(this);
    Type *expr_Type = this->getReturnType();

    nullptrCheck(expr_Type, succ->expr_->line_number, succ->expr_->char_number);

    Type *natType = new TypeNat();
    if (dynamic_cast<TypeAuto *>(expr_Type) || dynamic_cast<TypeVar *>(expr_Type))
    {
      if (!unify(expr_Type, natType, globalSubst))
      {
        std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
        exit(1);
      }
      expr_Type = applySubstitution(expr_Type, globalSubst);
      this->setReturnType(expr_Type);
    }

    if (dynamic_cast<TypeRecord *>(expr_Type) != nullptr)
    {
      std::cout << "ERROR_UNEXPECTED_RECORD" << std::endl;
      exit(1);
    }

    if (!typesCmp(expr_Type, new TypeNat()))
    {
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }

    this->setReturnType(new TypeNat());
  }

  void VisitTypeCheck::visitLogicNot(LogicNot *logic_not)
  {
    /* Code For LogicNot Goes Here */

    if (logic_not->expr_)
      logic_not->expr_->accept(this);
  }

  void VisitTypeCheck::visitPred(Pred *pred)
  {
    /* Code For Pred Goes Here */

    if (pred->expr_)
      pred->expr_->accept(this);
  }

  void VisitTypeCheck::visitIsZero(IsZero *is_zero)
  {
    // std::cout << "visitIsZero" << std::endl;

    if (is_zero->expr_)
    {
      is_zero->expr_->accept(this);
    }

    Type *exprType = this->getReturnType();

    Type *natType = new TypeNat();

    if (dynamic_cast<TypeAuto *>(exprType) || dynamic_cast<TypeVar *>(exprType))
    {
      // std::cout << "Inferring type as Nat by unification" << std::endl;
      if (!unify(exprType, natType, globalSubst))
      {
        std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
        exit(1);
      }
      exprType = applySubstitution(exprType, globalSubst);
      this->setReturnType(exprType);
    }

    if (!typesCmp(exprType, new TypeNat()))
    {
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }

    this->setReturnType(new TypeBool());
  }

  void VisitTypeCheck::visitFix(Fix *fix)
  {
    // std::cout << "visitFix" << std::endl;
    if (fix->expr_)
      fix->expr_->accept(this);
    Type *exprType = this->getReturnType();

    if (!isTypeFun(exprType))
    {
      std::cout << "ERROR_NOT_A_FUNCTION" << std::endl;
      exit(1);
    }

    TypeFun *funType = dynamic_cast<TypeFun *>(exprType);

    std::vector<Type *> paramTypes;
    for (ListType::iterator it = funType->listtype_->begin();
         it != funType->listtype_->end(); ++it)
    {
      paramTypes.push_back(*it);
    }
    if (paramTypes.size() != 1)
    {
      std::cout << "ERROR_INCORRECT_NUMBER_OF_ARGUMENTS" << std::endl;
      exit(1);
    }

    Type *paramType = paramTypes[0];
    Type *returnTypeOfFunction = funType->type_;

    // то что принимает должно быть одинаковым, как и то, что он возвращает
    if (!typesCmp(paramType, returnTypeOfFunction))
    {
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }

    this->setReturnType(paramType);
  }

  void VisitTypeCheck::visitNatRec(NatRec *nat_rec)
  {
    // std::cout << "visitNatRec" << std::endl;
    if (nat_rec->expr_1)
      nat_rec->expr_1->accept(this);
    Type *expr_1Type = this->getReturnType();

    if (nat_rec->expr_2)
      nat_rec->expr_2->accept(this);
    Type *expr_2Type = this->getReturnType();

    if (nat_rec->expr_3)
      nat_rec->expr_3->accept(this);
    Type *expr_3Type = this->getReturnType();

    nullptrCheck(expr_1Type, nat_rec->expr_1->line_number, nat_rec->expr_1->char_number);
    nullptrCheck(expr_2Type, nat_rec->expr_2->line_number, nat_rec->expr_2->char_number);
    nullptrCheck(expr_3Type, nat_rec->expr_3->line_number, nat_rec->expr_3->char_number);

    if (dynamic_cast<TypeBottom *>(expr_1Type) ||
        dynamic_cast<TypeBottom *>(expr_2Type) ||
        dynamic_cast<TypeBottom *>(expr_3Type))
    {
      this->setReturnType(new TypeBottom());
      return;
    }

    if (!typesCmp(expr_1Type, new TypeNat()))
    {
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }

    TypeFun *stepFunction = dynamic_cast<TypeFun *>(expr_3Type);
    if (!stepFunction)
    {
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }

    if (stepFunction->listtype_->size() != 1 ||
        !typesCmp(stepFunction->listtype_->front(), new TypeNat()))
    {
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }

    TypeFun *innerFunction = dynamic_cast<TypeFun *>(stepFunction->type_);
    if (!innerFunction)
    {
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }

    if (innerFunction->listtype_->size() != 1 ||
        !typesCmp(innerFunction->listtype_->front(), expr_2Type))
    {
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }

    if (!typesCmp(innerFunction->type_, expr_2Type))
    {
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }

    this->setReturnType(expr_2Type);
  }

  void VisitTypeCheck::visitFold(Fold *fold)
  {
    /* Code For Fold Goes Here */

    if (fold->type_)
      fold->type_->accept(this);
    if (fold->expr_)
      fold->expr_->accept(this);
  }

  void VisitTypeCheck::visitUnfold(Unfold *unfold)
  {
    /* Code For Unfold Goes Here */

    if (unfold->type_)
      unfold->type_->accept(this);
    if (unfold->expr_)
      unfold->expr_->accept(this);
  }

  void VisitTypeCheck::visitConstTrue(ConstTrue *const_true)
  {
    /* Code For ConstTrue Goes Here */

    this->setReturnType(new TypeBool());
  }

  void VisitTypeCheck::visitConstFalse(ConstFalse *const_false)
  {
    /* Code For ConstFalse Goes Here */

    this->setReturnType(new TypeBool());
  }

  void VisitTypeCheck::visitConstUnit(ConstUnit *const_unit)
  {
    /* Code For ConstUnit Goes Here */

    this->setReturnType(new TypeUnit());
  }

  void VisitTypeCheck::visitConstInt(ConstInt *const_int)
  {
    // std::cout << "visitConstInt" << std::endl;
    visitInteger(const_int->integer_);

    this->returnType = new TypeNat();
  }

  void VisitTypeCheck::visitConstMemory(ConstMemory *const_memory)
  {

    // std::cout << "visitConstMemory" << std::endl;
    Type *expectedType = this->getType();

    if (!expectedType)
    {
      std::cout << "ERROR_AMBIGUOUS_REFERENCE_TYPE" << std::endl;
      exit(1);
    }

    TypeRef *refType = dynamic_cast<TypeRef *>(expectedType);
    if (!refType)
    {
      std::cout << "ERROR_UNEXPECTED_MEMORY_ADDRESS" << std::endl;
      exit(1);
    }

    this->setReturnType(refType);
  }

  void VisitTypeCheck::visitVar(Var *var)
  {
    /* Code For Var Goes Here */
    // std::cout << "visitVar" << std::endl;
    defChecker(var->stellaident_, var->line_number);

    visitStellaIdent(var->stellaident_);

    this->setReturnType(this->variables[var->stellaident_].type);
  }

  void VisitTypeCheck::visitAPatternBinding(APatternBinding *a_pattern_binding)
  {
    /* Code For APatternBinding Goes Here */

    if (a_pattern_binding->expr_)
    {
      a_pattern_binding->expr_->accept(this);
    }
    Type *exprType = this->getReturnType();

    this->setType(exprType);

    if (a_pattern_binding->pattern_)
    {
      a_pattern_binding->pattern_->accept(this);
    }

    this->removeType();
  }

  void VisitTypeCheck::visitAVariantFieldType(AVariantFieldType *a_variant_field_type)
  {
    visitStellaIdent(a_variant_field_type->stellaident_);

    if (a_variant_field_type->optionaltyping_)
      a_variant_field_type->optionaltyping_->accept(this);
  }

  void VisitTypeCheck::visitARecordFieldType(ARecordFieldType *a_record_field_type)
  {
    /* Code For ARecordFieldType Goes Here */

    visitStellaIdent(a_record_field_type->stellaident_);
    if (a_record_field_type->type_)
      a_record_field_type->type_->accept(this);
    Type *field_Type = this->getReturnType();

    nullptrCheck(field_Type, a_record_field_type->type_->line_number, a_record_field_type->type_->char_number);
  }

  void VisitTypeCheck::visitATyping(ATyping *a_typing)
  {
    /* Code For ATyping Goes Here */

    if (a_typing->expr_)
      a_typing->expr_->accept(this);
    if (a_typing->type_)
      a_typing->type_->accept(this);
  }

  void VisitTypeCheck::visitListStellaIdent(ListStellaIdent *list_stella_ident)
  {
    for (ListStellaIdent::iterator it = list_stella_ident->begin(); it != list_stella_ident->end(); ++it)
    {
      visitStellaIdent(*it);
    }
  }

  void VisitTypeCheck::visitListExtensionName(ListExtensionName *list_extension_name)
  {
    for (ListExtensionName::iterator it = list_extension_name->begin(); it != list_extension_name->end(); ++it)
    {
      visitExtensionName(*it);
    }
  }

  void VisitTypeCheck::visitListExtension(ListExtension *list_extension)
  {
    for (ListExtension::iterator it = list_extension->begin(); it != list_extension->end(); ++it)
    {
      (*it)->accept(this);
    }
  }

  void VisitTypeCheck::visitListDecl(ListDecl *list_decl)
  {
    for (ListDecl::iterator it = list_decl->begin(); it != list_decl->end(); ++it)
    {
      (*it)->accept(this);
    }
  }

  void VisitTypeCheck::visitListLocalDecl(ListLocalDecl *list_local_decl)
  {
    for (ListLocalDecl::iterator it = list_local_decl->begin(); it != list_local_decl->end(); ++it)
    {
      (*it)->accept(this);
    }
  }

  void VisitTypeCheck::visitListAnnotation(ListAnnotation *list_annotation)
  {
    for (ListAnnotation::iterator it = list_annotation->begin(); it != list_annotation->end(); ++it)
    {
      (*it)->accept(this);
    }
  }

  void VisitTypeCheck::visitListParamDecl(ListParamDecl *list_param_decl)
  {
    std::vector<Type *> params;
    for (ListParamDecl::iterator it = list_param_decl->begin(); it != list_param_decl->end(); ++it)
    {
      (*it)->accept(this);
      Type *temp = this->getReturnType();
      params.push_back(temp);
    }

    this->setTypeData(params);
  }

  void VisitTypeCheck::visitListType(ListType *list_type)
  {

    std::vector<Type *> types;
    for (ListType::iterator it = list_type->begin(); it != list_type->end(); ++it)
    {
      (*it)->accept(this);
      Type *temp = this->getReturnType();
      types.push_back(temp);
    }
    this->setTypeData(types);
  }

  void VisitTypeCheck::visitListMatchCase(ListMatchCase *list_match_case)
  {

    std::vector<Type *> types;
    Type *input = getType();
    for (ListMatchCase::iterator it = list_match_case->begin(); it != list_match_case->end(); ++it)
    {
      this->setType(input);
      (*it)->accept(this);
      this->removeType();
      Type *temp = this->getReturnType();
      types.push_back(temp);
    }
    this->setTypeData(types);
  }

  void VisitTypeCheck::visitListPattern(ListPattern *list_pattern)
  {
    TypeTuple *input = (TypeTuple *)this->getType();

    ListType::iterator it1 = input->listtype_->begin();
    ListPattern::iterator it2 = list_pattern->begin();
    for (; it2 != list_pattern->end() && it1 != input->listtype_->end(); ++it2, ++it1)
    {
      this->setType((*it1));
      (*it2)->accept(this);
    }
  }

  void VisitTypeCheck::visitListLabelledPattern(ListLabelledPattern *list_labelled_pattern)
  {

    // std::cout << "visitListLabelledPattern" << std::endl;
    Type *input = this->getType();
    TypeRecord *recordType = dynamic_cast<TypeRecord *>(input);
    if (!recordType)
    {
      std::cout << "ERROR_UNEXPECTED_RECORD" << std::endl;
      exit(1);
    }
    ListRecordFieldType::iterator it2 = recordType->listrecordfieldtype_->begin();
    ListLabelledPattern::iterator it1 = list_labelled_pattern->begin();
    while (it1 != list_labelled_pattern->end() && it2 != recordType->listrecordfieldtype_->end())
    {
      ARecordFieldType *ARFT = (ARecordFieldType *)(*it2);
      ALabelledPattern *ALP = (ALabelledPattern *)(*it1);
      if (ARFT->stellaident_ != ALP->stellaident_)
      {
        std::cout << "ERROR_UNEXPECTED_FIELD_ACCESS" << std::endl;
        exit(1);
      }
      this->setType(ARFT->type_);
      (*it1)->accept(this);
      ++it1;
      ++it2;
    }
    if (it1 != list_labelled_pattern->end())
    {
      std::cout << "ERROR_UNEXPECTED_RECORD_FIELDS" << std::endl;
      exit(1);
    }
    if (it2 != recordType->listrecordfieldtype_->end())
    {
      std::cout << "ERROR_MISSING_RECORD_FIELDS" << std::endl;
      exit(1);
    }
  }

  void VisitTypeCheck::visitListBinding(ListBinding *list_binding)
  {
    std::vector<Type *> TypeCollector;
    for (ListBinding::iterator it = list_binding->begin(); it != list_binding->end(); ++it)
    {
      (*it)->accept(this);
      Type *temp = this->getReturnType();
      TypeCollector.push_back(temp);
    }
    this->setTypeData(TypeCollector);
  }

  void VisitTypeCheck::visitListExpr(ListExpr *list_expr)
  {
    std::vector<Type *> ExprCollector;
    for (ListExpr::iterator it = list_expr->begin(); it != list_expr->end(); ++it)
    {
      (*it)->accept(this);
      Type *temp = this->getReturnType();
      ExprCollector.push_back(temp);
    }
    this->setTypeData(ExprCollector);
  }

  void VisitTypeCheck::visitListPatternBinding(ListPatternBinding *list_pattern_binding)
  {
    for (ListPatternBinding::iterator it = list_pattern_binding->begin(); it != list_pattern_binding->end(); ++it)
    {
      (*it)->accept(this);
    }
  }

  void VisitTypeCheck::visitListVariantFieldType(ListVariantFieldType *list_variant_field_type)
  {
    for (ListVariantFieldType::iterator it = list_variant_field_type->begin(); it != list_variant_field_type->end(); ++it)
    {
      (*it)->accept(this);
    }
  }

  void VisitTypeCheck::visitListRecordFieldType(ListRecordFieldType *list_record_field_type)
  {
    for (ListRecordFieldType::iterator it = list_record_field_type->begin(); it != list_record_field_type->end(); ++it)
    {
      (*it)->accept(this);
    }
  }

  void VisitTypeCheck::visitInteger(Integer x)
  {
    /* Code for Integer Goes Here */
  }

  void VisitTypeCheck::visitChar(Char x)
  {
    /* Code for Char Goes Here */
  }

  void VisitTypeCheck::visitDouble(Double x)
  {
    /* Code for Double Goes Here */
  }

  void VisitTypeCheck::visitString(String x)
  {
    /* Code for String Goes Here */
  }

  void VisitTypeCheck::visitIdent(Ident x)
  {
    /* Code for Ident Goes Here */
  }

  void VisitTypeCheck::visitStellaIdent(StellaIdent x)
  {
    /* Code for StellaIdent Goes Here */
  }

  void VisitTypeCheck::visitExtensionName(ExtensionName x)
  {
    /* Code for ExtensionName Goes Here */
  }

  void VisitTypeCheck::visitMemoryAddress(MemoryAddress x)
  {
    /* Code for MemoryAddress Goes Here */
  }

  void VisitTypeCheck::visitDeclFunGeneric(DeclFunGeneric *decl_fun_generic)
  {
    // std::cout << "visitDeclFunGeneric: " << decl_fun_generic->stellaident_ << std::endl;

    // std::cout << "Environment before binding generic types:\n";
    // for (const auto &pair : this->variables)
    // std::cout << "  " << pair.first << " -> " << showObj->show(pair.second.type) << std::endl;
    std::map<std::string, varDetails> variablesCopy = this->variables;

    if (decl_fun_generic->listannotation_)
      decl_fun_generic->listannotation_->accept(this);

    visitStellaIdent(decl_fun_generic->stellaident_);

    if (decl_fun_generic->liststellaident_)
    {
      for (StellaIdent id : *(decl_fun_generic->liststellaident_))
      {
        Type *typeParam = new TypeVar(id);
        this->variables[id] = varDetails(id, typeParam, /*xCross=*/true);
        // std::cout << "  Added type variable: " << id << std::endl;
      }
    }

    // std::cout << "Environment after binding generic types:\n";
    // for (const auto &pair : this->variables)
    // std::cout << "  " << pair.first << " -> " << showObj->show(pair.second.type) << std::endl;

    if (decl_fun_generic->listparamdecl_)
      decl_fun_generic->listparamdecl_->accept(this);
    std::vector<Type *> paramTypes = this->getTypeData();

    if (decl_fun_generic->returntype_)
      decl_fun_generic->returntype_->accept(this);
    Type *declaredReturnType = this->getReturnType();

    if (decl_fun_generic->throwtype_)
      decl_fun_generic->throwtype_->accept(this);

    Type *funType = groupFun(paramTypes, declaredReturnType);

    if (decl_fun_generic->liststellaident_)
    {

      funType = new TypeForAll(decl_fun_generic->liststellaident_, funType);
    }

    this->addDeclaration(decl_fun_generic->stellaident_, funType, 0);

    if (decl_fun_generic->listdecl_)
      decl_fun_generic->listdecl_->accept(this);

    if (decl_fun_generic->expr_)
    {
      this->setType(declaredReturnType);
      decl_fun_generic->expr_->accept(this);
    }

    Type *inferredReturnType = this->getReturnType();

    // std::cout << "inferredReturnType before normalization is " << showObj->show(inferredReturnType) << std::endl;
    // std::cout << "declaredReturnType before normalizaion is " << showObj->show(declaredReturnType) << std::endl;

    Type *normInferred = normalizeTypeVariables(inferredReturnType);
    Type *normDeclared = normalizeTypeVariables(declaredReturnType);

    // std::cout << "normInferred after normalization is " << showObj->show(normInferred) << std::endl;
    // std::cout << "normDeclared after normalization is " << showObj->show(normDeclared) << std::endl;

    if (!typesCmp(normInferred, normDeclared))
    {
      std::cout << "ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION" << std::endl;
      exit(1);
    }

    // this->variables = variablesCopy;
  }

  void VisitTypeCheck::visitTypeAbstraction(TypeAbstraction *type_abstraction)
  {
    // std::cout << "visitTypeAbstraction" << std::endl;

    std::map<std::string, varDetails> oldVariables = this->variables;

    if (type_abstraction->liststellaident_)
    {
      for (StellaIdent id : *(type_abstraction->liststellaident_))
      {
        this->variables[id] = varDetails(id, freshTypeVar(), true);
        // std::cout << "  Bound type variable in TypeAbstraction: " << id << std::endl;
      }
    }

    if (type_abstraction->expr_)
      type_abstraction->expr_->accept(this);

    Type *bodyType = this->getReturnType();

    if (type_abstraction->liststellaident_ != nullptr)
    {
      Type *univType = new TypeForAll(type_abstraction->liststellaident_, bodyType);
      this->setReturnType(univType);
    }
    else
    {
      this->setReturnType(bodyType);
    }

    this->variables = oldVariables;
  }

  void VisitTypeCheck::visitTypeApplication(TypeApplication *type_application)
  {
    // std::cout << "visitTypeApplication" << std::endl;
    if (type_application->expr_)
      type_application->expr_->accept(this);
    Type *funType = this->getReturnType();

    std::vector<Type *> typeArgs;
    if (type_application->listtype_)
    {
      type_application->listtype_->accept(this);
      typeArgs = this->getTypeData();
    }

    // std::cout << "funType is " << showObj->show(funType) << std::endl;

    funType = normalizeTypeVariables(applySubstitution(funType, globalSubst));

    // std::cout << "Normalized funType is " << showObj->show(funType) << std::endl;
    TypeForAll *univType = dynamic_cast<TypeForAll *>(funType);
    if (!univType)
    {
      if (!typeArgs.empty())
      {
        std::cout << "ERROR_NOT_A_GENERIC_FUNCTION" << std::endl;
        exit(1);
      }
      this->setReturnType(funType);
      return;
    }

    ListStellaIdent *paramList = univType->liststellaident_;
    if (paramList->size() != typeArgs.size())
    {
      std::cout << "ERROR_INCORRECT_NUMBER_OF_TYPE_ARGUMENTS" << std::endl;
      exit(1);
    }

    Substitution localSubst;
    auto it = paramList->begin();
    auto argIt = typeArgs.begin();
    for (; it != paramList->end() && argIt != typeArgs.end(); ++it, ++argIt)
    {
      std::string typeParamName = *it;
      localSubst[typeParamName] = *argIt;
    }

    Type *instantiatedType = applySubstitution(univType->type_, localSubst);
    Type *normInstantiated = normalizeTypeVariables(instantiatedType);
    // std::cout << "Instantiated type (before dropping quantifier): " << showObj->show(normInstantiated) << std::endl;

    if (auto u = dynamic_cast<TypeForAll *>(normInstantiated))
    {
      normInstantiated = u->type_;
    }
    // std::cout << "Instantiated type (after dropping quantifier): " << showObj->show(normInstantiated) << std::endl;

    this->setReturnType(normInstantiated);
  }

  void VisitTypeCheck::visitTypeForAll(TypeForAll *type_for_all)
  {
    // std::cout << "visitTypeForAll" << std::endl;
    // std::cout << "  Current environment:\n";
    // for (const auto &pair : this->variables)
    //   std::cout << "    " << pair.first << " -> " << showObj->show(pair.second.type) << std::endl;
    auto oldVariables = this->variables;

    if (type_for_all->liststellaident_)
    {
      for (StellaIdent id : *(type_for_all->liststellaident_))
      {
        this->variables[id] = varDetails(id, freshTypeVar(), true);
        // std::cout << "  Bound type variable: " << id << std::endl;
      }
    }

    if (type_for_all->type_)
      type_for_all->type_->accept(this);

    // std::cout << "Environment after visitTypeForAll:\n";
    // for (const auto &pair : this->variables)
    //   std::cout << "  " << pair.first << " -> " << showObj->show(pair.second.type) << std::endl;

    Type *bodyType = this->getReturnType();
    TypeForAll *result = new TypeForAll(type_for_all->liststellaident_, bodyType);

    this->variables = oldVariables;

    this->setReturnType(result);
  }
}